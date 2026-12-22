use super::*;
use crate::spec_trace::spec_step;

pub(super) fn claim_id(claim: &successor::Claim) -> Option<usize> {
    match claim {
        successor::Claim::Entry(claim) => claim.id(),
        successor::Claim::Flat { id, .. } => id.map(|id| id as usize),
        _ => None,
    }
}

impl<'model> Search<'_, 'model> {
    pub(super) fn store(
        &self,
        parent: usize,
        successor: &successor::Prepared<'model>,
        store: &mut WorkerStore<'model>,
        t: usize,
    ) -> Option<usize> {
        let has_id = self.claim_ids() && claim_id(&successor.claim).is_some();
        if self.stopped.load(Ordering::Relaxed) && !has_id {
            return None;
        }
        let at_once_id = self
            .claim_ids()
            .then(|| claim_id(&successor.claim))
            .flatten();
        #[cfg(feature = "spec-trace")]
        let atomic = (at_once_id.is_none()).then(crate::spec_trace::atomic_section);
        let id = if let Some(id) = at_once_id {
            id
        } else {
            let max_states = self.limit.map_or(usize::MAX - 2, |limit| limit.max_states);
            let states = self.next_id.load(Ordering::Relaxed);
            if states >= max_states
                || !search_lifecycle::take_state(self.options, self.limit, states)
            {
                self.stop_at_limit();
                return None;
            }
            if self.limit.is_none() {
                self.next_id.fetch_add(1, Ordering::Relaxed)
            } else {
                match self
                    .next_id
                    .try_update(Ordering::Relaxed, Ordering::Relaxed, |id| {
                        (id < max_states).then(|| id + 1)
                    }) {
                    Ok(id) => id,
                    Err(_) => {
                        self.stop_at_limit();
                        return None;
                    }
                }
            }
        };
        if at_once_id.is_none()
            && let Err(message) = self.check_taken_id(id)
        {
            self.fail_with_message(message);
            return None;
        }
        spec_step!("worker_store_store_fetch_add", id = id);
        #[cfg(feature = "spec-trace")]
        drop(atomic);
        crate::ledger_scope!(PendingStates);
        let state = successor.raw_fingerprint.map_or_else(
            || {
                Row::new(
                    successor.encoded.as_ref().expect("legacy row bytes"),
                    self.options.fingerprint,
                )
            },
            |fp| Row::Fingerprint(encoding::row_bytes(fp)),
        );
        let key = self
            .uses_keys
            .then(|| successor.key.as_ref().expect("exact row key").clone());
        let label = transitions::intern_label_memo(
            &successor.transition,
            &mut store.labels,
            &mut store.label_ids,
            &mut store.label_memo,
        );
        let held = successor
            .held
            .then(|| successor.key.as_ref().expect("held row key"));
        let shared = state.state().map_or(0, |state| {
            memory::shared_row_bytes(state, key.as_ref(), held)
        });
        self.disk.count(successor.raw_len);
        store.states.push(PendingState {
            captured: (self.edge_data()
                && (self.ram_phase() || (self.at_once_phase() && self.captures_graph())))
            .then(|| {
                successor
                    .encoded
                    .clone()
                    .unwrap_or_else(|| EncodedState::encode(&successor.transition.successor))
            }),
            id,
            state,
            key,
            parent: Parent::new(parent, label),
            claim: match &successor.claim {
                successor::Claim::Entry(claim) => Some(Arc::clone(claim)),
                successor::Claim::Flat { .. }
                | successor::Claim::Seen
                | successor::Claim::Guess
                | successor::Claim::GuessNo => None,
            },
            fingerprint: successor.fingerprint,
            shared,
            idx: t as u32,
        });
        spec_step!("worker_store_store_pending");
        if successor.action_stopped {
            store.action_stopped.push(id);
        }
        if successor.stopped {
            store.constraint_stopped.push(id);
        }
        for constraint in &successor.failed_constraints {
            store.constraint_failures.push((id, constraint.clone()));
        }
        if let successor::Claim::Entry(claim) = &successor.claim
            && at_once_id.is_none()
        {
            #[cfg(feature = "spec-trace")]
            let atomic = crate::spec_trace::atomic_section();
            self.seen.assign_pending(claim, id);
            spec_step!("seen_entry_assign", id = id);
            #[cfg(feature = "spec-trace")]
            drop(atomic);
        }
        Some(id)
    }

    pub(super) fn with_claim_id<T>(
        &self,
        claim: impl FnOnce(&dyn Fn() -> Option<usize>) -> T,
    ) -> T {
        let rejected = std::cell::Cell::new(None);
        let result = claim(&|| {
            let id = self.take_claim_id()?;
            match self.check_taken_id(id) {
                Ok(_) => Some(id),
                Err(message) => {
                    rejected.set(Some(message));
                    None
                }
            }
        });
        if let Some(message) = rejected.into_inner() {
            self.fail_with_message(message);
        }
        result
    }

    fn take_claim_id(&self) -> Option<usize> {
        if self.limit_deferred() {
            return (!self
                .options
                .budget
                .as_ref()
                .is_some_and(|budget| budget.expired()))
            .then(|| self.next_id.fetch_add(1, Ordering::Relaxed));
        }
        let max_states = self.limit.map_or(usize::MAX - 2, |limit| limit.max_states);
        let states = self.next_id.load(Ordering::Relaxed);
        if states >= max_states || !search_lifecycle::take_state(self.options, self.limit, states) {
            return None;
        }
        self.next_id
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |id| {
                (id < max_states).then(|| id + 1)
            })
            .ok()
    }

    fn check_taken_id(&self, id: usize) -> Result<u32, String> {
        let numbered = if self.cut_possible() {
            crate::explore::id_limit::provisional_state_id(id)
        } else {
            crate::explore::id_limit::state_id(id)
        };
        numbered.inspect_err(|_| {
            self.next_id.fetch_sub(1, Ordering::Relaxed);
        })
    }

    pub(super) fn stop_at_limit(&self) {
        let mut shared = self.shared.lock_any();
        shared.graph.incomplete = true;
        self.stopped.store(true, Ordering::Relaxed);
    }

    pub(super) fn merge_worker(&self, shared: &mut Shared<'model>, mut store: WorkerStore<'model>) {
        let remap: Vec<_> = store
            .labels
            .into_iter()
            .map(|label| {
                *shared.labels.entry(label).or_insert_with_key(|label| {
                    let id = u32::try_from(shared.graph.labels.len())
                        .expect("native transition label count exceeds u32");
                    shared.graph.labels.push(label.clone());
                    id
                })
            })
            .collect();
        for state in &mut store.states {
            state.parent.label = remap[state.parent.label as usize];
        }
        for better in &mut store.better {
            better.label = remap[better.label as usize];
        }
        shared.joined.better.append(&mut store.better);
        shared.joined.view_better.append(&mut store.view_better);
        shared.joined.cut.absorb(&mut store.tally);
        if !store.states.is_empty() {
            shared.worker_pending.push(store.states);
        }
        self.note_edge_hold(shared, &store.at_once);
        shared.at_once_edges.append(&mut store.at_once);
        shared.candidate_guesses += store.candidates.guesses();
        if !store.candidates.is_empty() && !seen::fault_now("lose-buffer") {
            shared.candidate_parts.push(store.candidates);
        }
        if self.renum.is_some() {
            shared.joined.action_stopped.extend(store.action_stopped);
            shared
                .joined
                .constraint_stopped
                .extend(store.constraint_stopped);
            shared
                .joined
                .constraint_failures
                .extend(store.constraint_failures);
        } else {
            shared.graph.action_stopped.extend(store.action_stopped);
            shared
                .graph
                .constraint_stopped
                .extend(store.constraint_stopped);
            count_failures(&mut shared.graph, store.constraint_failures);
        }
    }

    pub(super) fn merge_states(&self, shared: &mut Shared<'model>) -> Result<(), RuntimeError> {
        crate::phase_span!(RAM_MERGE);
        crate::ledger_scope!(Graph);
        let mut parts = std::mem::take(&mut shared.next_parts);
        if shared.worker_pending.is_empty() {
            debug_assert!(parts.is_empty());
            self.cut_empty_level(shared)?;
            return Ok(());
        }
        let mut pending = std::mem::take(&mut shared.worker_pending);
        let start = shared.graph.states.len();
        let count: usize = pending.iter().map(Vec::len).sum();
        self.renumber_level(shared, &mut pending, &mut parts, start, count)?;
        let count: usize = pending.iter().map(Vec::len).sum();
        let graph = &mut shared.graph;
        let end = start + count;
        debug_assert_eq!(end, self.next_id.load(Ordering::Relaxed));
        if self.edge_data() && self.ram_phase() {
            let exact = self.seen.is_exact();
            self.seen_disk
                .note_ram_ids(pending.iter().flatten().map(|stored| {
                    let key: &[u8] = if exact {
                        stored
                            .key
                            .as_ref()
                            .or_else(|| stored.state.state())
                            .map_or(&[][..], EncodedState::as_bytes)
                    } else {
                        &[]
                    };
                    (stored.fingerprint, key, stored.id as u32)
                }));
        }
        if graph.states.is_resident() && graph.keys.is_resident() {
            graph.states.resize_rows(end);
            if self.uses_keys {
                graph.keys.resize_rows(end);
            }
            graph.parents.in_memory().resize(end, None);
            let published: Box<dyn Iterator<Item = PendingState>> = if self.at_once {
                Box::new(MergeById::new(pending))
            } else {
                Box::new(pending.into_iter().flatten())
            };
            for stored in published {
                assert!((start..end).contains(&stored.id));
                self.state_published(graph, &stored);
                graph.state_bytes += stored.state.held_bytes()
                    + stored.key.as_ref().map_or(0, EncodedState::allocated_bytes);
                graph.shared_bytes += stored.shared;
                graph.states.set_row(stored.id, stored.state);
                if let Some(key) = stored.key {
                    graph.keys.set_row(stored.id, Row::State(key));
                }
                graph.parents.in_memory()[stored.id] = Some(stored.parent);
                seen::settings::observe_published_row(stored.id, stored.fingerprint, "ram");
                if let Some(claim) = &stored.claim {
                    self.seen.release_stored_key(claim, stored.fingerprint);
                }
            }
        } else {
            self.append_in_id_order(graph, pending, start, count)?;
        }
        let by_id = self.renum.is_some()
            || (self.options.workers > 1 && !self.options.disabled_optimizations.frontier_order);
        let next = next_level(parts, start, count, by_id, self.renum.is_some());
        if shared.next.is_empty() {
            shared.next = next;
        } else {
            shared.next.extend(next);
        }
        Ok(())
    }

    fn append_in_id_order(
        &self,
        graph: &mut Graph<'model>,
        pending: Vec<Vec<PendingState>>,
        start: usize,
        count: usize,
    ) -> Result<(), RuntimeError> {
        let mut slots: Vec<Option<PendingState>> =
            std::iter::repeat_with(|| None).take(count).collect();
        for stored in pending.into_iter().flatten() {
            let slot = stored.id - start;
            debug_assert!(slots[slot].is_none());
            slots[slot] = Some(stored);
        }
        for stored in slots {
            self.append_state(graph, stored.expect("reserved state ID has a state"))?;
        }
        Ok(())
    }

    pub(super) fn merge_chunk(
        &self,
        shared: &mut Shared<'model>,
        writer: Option<&mut level_file::LevelWriter>,
    ) -> Result<(), RuntimeError> {
        crate::phase_span!(MERGE_CHUNK);
        let parts = std::mem::take(&mut shared.next_parts);
        if shared.worker_pending.is_empty() {
            debug_assert!(parts.is_empty());
            return Ok(());
        }
        let pending = std::mem::take(&mut shared.worker_pending);
        let graph = &mut shared.graph;
        let start = graph.states.len();
        let count: usize = pending.iter().map(Vec::len).sum();
        debug_assert_eq!(start + count, self.next_id.load(Ordering::Relaxed));
        let mut direct = if self.direct_filter_no() && self.seen_disk.is_on() {
            vec![Fingerprint(0, 0); count]
        } else {
            Vec::new()
        };
        if !direct.is_empty() {
            for row in pending.iter().flatten() {
                direct[row.id - start] = row.fingerprint;
            }
        }
        self.append_in_id_order(graph, pending, start, count)?;
        let fail = |error| engine_error(self.explorer, error);
        let spill = graph
            .spill
            .as_mut()
            .expect("a level on disk has a spill folder");
        spill.reserve(9 * count as u64, start).map_err(fail)?;
        self.disk
            .write_flags(graph, start, start + count)
            .map_err(fail)?;
        let Some(writer) = writer else {
            return Ok(());
        };
        let mut states: Vec<Option<EncodedState>> =
            std::iter::repeat_with(|| None).take(count).collect();
        for (id, encoded, _) in parts.into_iter().flatten() {
            states[id - start] = Some(encoded);
        }
        let held = graph.states.len();
        for (index, state) in states.into_iter().enumerate() {
            let id = start + index;
            let flags = disk::record_flags(graph, id, state.is_some());
            let spill = graph
                .spill
                .as_mut()
                .expect("a level on disk has a spill folder");
            let bytes = state.as_ref().map_or(&[][..], EncodedState::as_bytes);
            writer
                .push(id, flags, bytes, &mut |bytes| spill.reserve(bytes, held))
                .map_err(|error| engine_error(self.explorer, error))?;
            if let Some(&fp) = direct.get(index) {
                self.seen
                    .commit_pending(fp, u64::MAX, (u32::MAX, u32::MAX))
                    .map_err(|e| engine_error(self.explorer, e))?;
            }
        }
        if !direct.is_empty() {
            crate::observe::engine_event("filter_direct", || serde_json::json!({"stored":count}));
        }
        Ok(())
    }

    pub(super) fn append_state(
        &self,
        graph: &mut Graph<'model>,
        stored: PendingState,
    ) -> Result<(), RuntimeError> {
        self.append_state_rows(graph, stored, None)
    }

    pub(super) fn append_state_rows(
        &self,
        graph: &mut Graph<'model>,
        stored: PendingState,
        parent_fault: Option<&str>,
    ) -> Result<(), RuntimeError> {
        debug_assert_eq!(graph.states.len(), stored.id);
        self.state_published(graph, &stored);
        graph.count_row(&stored.state, stored.key.as_ref(), None);
        push_spilled_state(graph, stored.state, stored.key, stored.idx)
            .map_err(|error| engine_error(self.explorer, error))?;
        if seen::settings::suffix_probe() {
            crate::observe::engine_event(
                "seen_state_published",
                || serde_json::json!({ "id": stored.id }),
            );
        }
        if let Some(message) = parent_fault {
            return Err(engine_error(self.explorer, message.into()));
        }
        graph
            .parents
            .push(Some(stored.parent))
            .map_err(|error| engine_error(self.explorer, error))?;
        if let Some(claim) = &stored.claim {
            self.seen.release_stored_key(claim, stored.fingerprint);
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "worker_store_tests.rs"]
mod tests;

#[path = "worker_store_merge.rs"]
mod merge;
use merge::MergeById;

#[path = "worker_store_level.rs"]
mod level;
use level::next_level;

pub(super) fn count_failures(graph: &mut Graph<'_>, failures: Vec<(usize, String)>) {
    for (_, name) in failures {
        *graph
            .constraint_counts
            .get_mut(&name)
            .expect("reported constraint belongs to spec") += 1;
    }
}
