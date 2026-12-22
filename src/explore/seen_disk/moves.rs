use super::*;
use crate::explore::worker_panic::LockAny;

impl<'model> Search<'_, 'model> {
    pub(in super::super) fn seen_disk_wanted(&self) -> bool {
        (self.seen.is_flat() || self.seen.is_exact())
            && self.memory_limit.is_some()
            && self.options.seen_disk_possible()
    }

    pub(in super::super) fn move_rule(
        &self,
        shared: &Shared<'model>,
        resident: Option<u64>,
    ) -> Option<&'static str> {
        if self.seen_disk.is_on() || !self.seen_disk_wanted() {
            return None;
        }
        if let Some(states) = settings::move_at_states() {
            return (shared.graph.states.len() >= states).then_some("test");
        }
        let limit = self.memory_limit?;
        let estimate = estimated_graph_bytes(&shared.graph, self.seen, shared.frontier_bytes)
            .saturating_add(self.explorer.parked_worker_caches_bytes());
        let growth = resident.map(|now| {
            let previous = self.seen_disk.previous_join.swap(now, Ordering::Relaxed);
            let from = if previous == 0 {
                crate::memory::start_resident()
            } else {
                previous
            };
            now.saturating_sub(from)
        });
        let (due, bytes) = if self.seen.is_exact() {
            let bytes = self.seen.old_table_bytes();
            (
                bytes >= 1 << 20 && estimate.saturating_add(bytes) > limit,
                bytes,
            )
        } else {
            let (len, slots, bytes) = self.seen.flat_load();
            let due = bytes >= 1 << 20 && (len as u128) * 100 >= (slots as u128) * 70;
            let growth = self.seen.flat_growth_bytes(bytes);
            (due && estimate.saturating_add(growth) > limit, bytes)
        };
        if due {
            Some("estimate")
        } else if self.spare_move(resident, growth, bytes, limit) {
            Some("spare")
        } else {
            self.resident_move(shared, bytes, limit, resident)
                .then_some("resident")
        }
    }

    pub(in super::super) fn move_seen(
        &self,
        shared: &mut Shared<'model>,
        rule: &'static str,
    ) -> Result<(), SeenError> {
        crate::phase_span!(SEEN_MOVE);
        self.move_seen_with(shared, rule, false)
    }

    pub(in super::super) fn enter_candidate_mode(
        &self,
        shared: &mut Shared<'model>,
        rule: &'static str,
        mut ids: EntryIds,
    ) -> Result<(), SeenError> {
        if self.seen_disk.is_on() {
            return Ok(());
        }
        let exact = self.seen.is_exact();
        let wrong_mode = match ids {
            EntryIds::No => false,
            EntryIds::Fingerprints(_) => exact,
            EntryIds::Rows => !exact,
        };
        if wrong_mode {
            return Err(format!(
                "the entry of the seen set on disk names IDs of the other mode: {} in {} mode",
                if exact {
                    "the fingerprints of initial states"
                } else {
                    "the rows"
                },
                if exact { "exact" } else { "fingerprint" },
            )
            .into());
        }
        if !matches!(ids, EntryIds::No) && self.options.seen_filter_entries.is_some() {
            return Err(
                "the seen set on disk cannot keep state IDs while the disk fingerprint filter is \
                 on (--seen-filter-entries): the filter reads runs of fingerprints without IDs. \
                 Both together are not supported yet; run \
                 without --seen-filter-entries"
                    .to_string()
                    .into(),
            );
        }
        let initial = match &mut ids {
            EntryIds::Fingerprints(list) => {
                entry_list(std::mem::take(list), shared.graph.states.len())?
            }
            _ => Vec::new(),
        };
        let map_bytes = initial.capacity() * std::mem::size_of::<(Fingerprint, StateId)>();
        memory::add_seen_entry_ids(map_bytes);
        memory::observation::event(
            &shared.graph,
            self.seen,
            shared.frontier_bytes,
            self.memory_limit,
            "seen_entry_ids",
        );
        {
            let mut files = self.seen_disk.files.lock_any();
            files.ids = !matches!(ids, EntryIds::No);
            files.initial = initial;
            files.initial_used = 0;
            files.initial_out_of_order = 0;
            files.initial_last = 0;
        }
        let moved = self.move_seen_with(shared, rule, true);
        let mut files = self.seen_disk.files.lock_any();
        let (listed, used) = (files.initial.len(), files.initial_used);
        let out_of_order = files.initial_out_of_order;
        if let EntryIds::Fingerprints(list) = &mut ids {
            *list = std::mem::take(&mut files.initial);
        }
        if moved.is_err() {
            files.ids = false;
        }
        drop(files);
        if listed > 0 {
            crate::observe::engine_event("seen_entry_lookups", || {
                serde_json::json!({
                    "table_bytes": map_bytes,
                    "lookups": used,
                    "out_of_order": out_of_order,
                })
            });
        }
        let noted = moved.and_then(|()| self.note_entry_ids(shared, &ids).map_err(SeenError::from));
        drop(ids);
        memory::sub_seen_entry_ids(map_bytes);
        noted?;
        if used != listed {
            return Err(format!(
                "the seen set on disk lost an ID at its move: count 5: {listed} initial IDs given \
                 and {used} used by the table"
            )
            .into());
        }
        Ok(())
    }

    fn move_seen_with(
        &self,
        shared: &mut Shared<'model>,
        rule: &'static str,
        early: bool,
    ) -> Result<(), SeenError> {
        let started = Instant::now();
        let exact = self.seen.is_exact();
        let (len, table) = if exact {
            (shared.graph.states.len(), self.seen.old_table_bytes())
        } else {
            let (len, slots, _) = self.seen.flat_load();
            (len, ((slots as u128) * 72 / 100) as usize)
        };
        let mut cap = self.recent_cap(table);
        if early {
            cap = EARLY_CAP;
        } else if !exact && let Some(limit) = self.memory_limit.filter(|&limit| limit != 0) {
            cap = cap.min((limit / 2048).max(1));
        }
        if exact {
            let mut files = self.seen_disk.files.lock_any();
            files.runs = (0..PARTITIONS).map(|_| Vec::new()).collect();
            self.seen.set_recent_run_bytes(files.runs_memory_bytes());
            files.cap = cap;
            files.sweeps = 0;
            files.headroom = (files.cap / 16).max(1);
            files.moved_at = shared.graph.states.len();
            files.early = early;
        }
        let (runs, longest) = if exact {
            let Some((made, longest)) = self.move_exact(shared)? else {
                return Ok(());
            };
            (self.list_runs(shared, made)?, longest)
        } else {
            (self.sweep(shared)?, 16)
        };
        self.check_stored(shared)?;
        if !exact {
            let mut files = self.seen_disk.files.lock_any();
            files.cap = cap;
            files.sweeps = 0;
            files.headroom = (cap / 16).max(1);
            files.moved_at = shared.graph.states.len();
            files.early = early;
        }
        self.seen_disk.on.store(true, Ordering::Relaxed);
        self.rebase_recent_age();
        self.reset_recent_headroom();
        if !self.options.disabled_optimizations.join_trim {
            if let Some(after) = return_freed_memory("seen-move") {
                self.seen_disk.trimmed.store(after, Ordering::Relaxed);
            }
            self.seen_disk
                .trim_after_move
                .store(true, Ordering::Relaxed);
        }
        #[cfg(test)]
        MOVES.fetch_add(1, Ordering::Relaxed);
        crate::observe::engine_event("seen_move", || {
            serde_json::json!({
                "states": shared.graph.states.len(),
                "entries": len,
                "runs": runs,
                "exact": exact,
                "rule": rule,
                "early": early,
                "longest_key": longest,
                "cap": cap,
                "table": table,
                "ms": crate::observe::ms(started.elapsed()),
            })
        });
        Ok(())
    }
}
