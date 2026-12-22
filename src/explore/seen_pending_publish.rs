use super::*;
use crate::explore::worker_panic::LockAny;

struct JoinLog {
    start: Instant,
    level: usize,
    candidates: u64,
    pending_new: usize,
    committed: u64,
    reason: &'static str,
    oversized: Option<PrefixCount>,
}

#[derive(serde::Serialize)]
struct PrefixCount {
    first_unresolved: Option<(u32, u32)>,
    before_cutoff: usize,
    before_cutoff_by_first_claimant: usize,
    other_blocker: Option<&'static str>,
    eligible: usize,
    next_distinct_unresolved: Option<(u32, u32)>,
    additional_after_first: usize,
    additional_after_1_2_4_8: [usize; 4],
    distinct_maybes_capped_at_9: usize,
}

impl Drop for JoinLog {
    fn drop(&mut self) {
        crate::observe::engine_event("filter_join", || {
            serde_json::json!({
                "level": self.level, "candidates": self.candidates, "pending_new": self.pending_new,
                "committed": self.committed, "not_committed": self.candidates - self.committed,
                "reason": self.reason, "ms": crate::observe::ms(self.start.elapsed()),
                "oversized_prefix":self.oversized
            })
        });
    }
}

impl<'model> Search<'_, 'model> {
    fn measure_oversized_prefix(&self, parts: &[Buffers]) -> Option<PrefixCount> {
        let mut maybes: Vec<((u32, u32), u128)> = Vec::with_capacity(9);
        for c in parts.iter().flat_map(Buffers::unresolved) {
            let key = (c.position, c.t);
            if maybes.len() == 9 && key >= maybes[8].0 {
                continue;
            }
            if let Some(i) = maybes.iter().position(|&(_, fp)| fp == c.fp) {
                if maybes[i].0 <= key {
                    continue;
                }
                maybes.remove(i);
            }
            if maybes.len() == 9 {
                maybes.pop();
            }
            let i = maybes.partition_point(|&(at, _)| at < key);
            maybes.insert(i, (key, c.fp));
        }
        let cutoff = maybes.first().map(|m| m.0);
        let barriers = [1, 2, 4, 8].map(|k| maybes.get(k).map(|m| m.0));
        let before = |key| cutoff.is_none_or(|limit| key < limit);
        let mut winners = 0;
        let mut first = 0;
        let mut additional = [0; 4];
        for c in parts.iter().flat_map(Buffers::pending_claims) {
            let fp = Fingerprint((c.fp >> 64) as u64, c.fp as u64);
            let winner = self.seen.pending_parent(fp, c.token).ok()?;
            winners += usize::from(before(winner));
            if cutoff.is_some_and(|at| winner > at) {
                for (n, barrier) in additional.iter_mut().zip(barriers) {
                    *n += usize::from(barrier.is_none_or(|at| winner < at));
                }
            }
            first += usize::from(before((c.position, c.t)));
        }
        let files = self.seen_disk.files.lock_any();
        let blocker = if self.options.stop_at_first {
            Some("stop_at_first")
        } else if self.seen_disk.pending_stop() {
            Some("pending_stop")
        } else if files.level.is_some() {
            Some("earlier_chunk_unresolved")
        } else if files
            .runs
            .iter()
            .any(|r| r.len() >= confirm::merge::TIER_RUNS)
        {
            Some("run_count_limit")
        } else {
            None
        };
        Some(PrefixCount {
            first_unresolved: cutoff,
            before_cutoff: winners,
            before_cutoff_by_first_claimant: first,
            other_blocker: blocker,
            eligible: if blocker.is_none() { winners } else { 0 },
            next_distinct_unresolved: barriers[0],
            additional_after_first: if blocker.is_none() { additional[0] } else { 0 },
            additional_after_1_2_4_8: if blocker.is_none() {
                additional
            } else {
                [0; 4]
            },
            distinct_maybes_capped_at_9: maybes.len(),
        })
    }
    pub(super) fn observe_confirmation_failure(
        &self,
        graph: &Graph<'model>,
        id: usize,
        fp: Fingerprint,
    ) {
        let parent = |id| graph.parents.get(id).ok().map(|p| p.flatten().is_some());
        crate::observe::engine_event("confirmation_parent_failed", || {
            serde_json::json!({
                "id":id, "state_rows":graph.states.len(), "parent_present":parent(id),
                "constraint_stopped":graph.constraint_stopped.contains(&id),
                "action_stopped":graph.action_stopped.contains(&id),
                "pinned":self.seen.flat_pin_probe(fp),
                "previous_parent_present":id.checked_sub(1).and_then(parent),
                "previous_transition_index":id.checked_sub(1).and_then(|prev|graph.states.trace_index(prev).ok().flatten())
            })
        });
    }
    pub(in crate::explore) fn publish_pending_chunk(
        &self,
        file: &level_file::LevelFile,
        writer: &mut level_file::LevelWriter,
        level: usize,
    ) -> Result<(), SeenError> {
        crate::phase_span!(PUBLISH_PENDING);
        crate::ledger_scope!(Graph);
        let start = crate::observe::engine_log_on().then(Instant::now);
        let mut shared = self.shared.lock_any();
        let count = shared.candidate_guesses;
        let mut log = start.map(|start| JoinLog {
            start,
            level,
            candidates: count,
            committed: 0,
            reason: "error",
            oversized: None,
            pending_new: shared
                .candidate_parts
                .iter()
                .map(Buffers::pending_new_count)
                .sum(),
        });
        let skipped = if count == 0 {
            Some("empty")
        } else if count > batch_size() as u64 {
            Some("batch_limit")
        } else if count > (late_buffer() / size_of::<Cand>()) as u64 {
            Some("byte_limit")
        } else if self.options.stop_at_first {
            Some("stop_at_first")
        } else if self.seen_disk.pending_stop() {
            Some("pending_stop")
        } else {
            None
        };
        if let Some(reason) = skipped {
            if let Some(l) = &mut log {
                l.reason = reason;
                if matches!(reason, "batch_limit" | "byte_limit")
                    && crate::observe::engine_counters_on()
                {
                    l.oversized = self.measure_oversized_prefix(&shared.candidate_parts);
                }
            }
            return Ok(());
        }
        let files = self.seen_disk.files.lock_any();
        if let Some(earlier) = &files.level {
            if let Some(l) = &mut log {
                l.reason = "earlier_chunk_unresolved";
            }
            if settings::publication_probe() {
                crate::observe::engine_event("join_behind_unresolved_chunk", || {
                    serde_json::json!({
                        "level":level, "state_rows":shared.graph.states.len(),
                        "earlier_candidates":earlier.entries(), "candidates":count,
                        "all_no":shared.candidate_parts.iter().all(|p|p.first_unresolved().is_none()),
                        "first_new":shared.candidate_parts.iter().filter_map(Buffers::first_deferred_new).min()
                    })
                });
            }
            return Ok(());
        }
        if files
            .runs
            .iter()
            .any(|r| r.len() >= confirm::merge::TIER_RUNS)
        {
            if let Some(l) = &mut log {
                l.reason = "run_count_limit";
            }
            return Ok(());
        }
        drop(files);
        if shared
            .candidate_parts
            .iter()
            .map(Buffers::guesses)
            .sum::<u64>()
            != count
        {
            return Err("pending publication lost a candidate buffer".into());
        }
        let cutoff = shared
            .candidate_parts
            .iter()
            .filter_map(Buffers::first_unresolved)
            .min();
        let mut batch = Vec::new();
        for part in &mut shared.candidate_parts {
            part.extract_prefix(self.seen, cutoff, &mut batch)?;
        }
        if batch.is_empty() {
            if let Some(l) = &mut log {
                l.reason = "no_safe_prefix";
            }
            return Ok(());
        }
        shared.candidate_guesses -= batch.len() as u64;
        shared.candidate_parts.retain(|part| !part.is_empty());
        let first_deferred = shared
            .candidate_parts
            .iter()
            .filter_map(Buffers::first_deferred_new)
            .min();
        drop(shared);
        batch.sort_unstable_by_key(|row| (row.position, row.t));
        let made = self.make_late(file, &batch)?;
        let mut shared = self.shared.lock_any();
        let first = shared.graph.states.len();
        for (cand, made) in batch.iter().zip(made) {
            if self.stop_with_shared(&mut shared) {
                break;
            }
            debug_assert!(self.publish_stop_key().is_none());
            let id = shared.graph.states.len();
            if !search_lifecycle::take_state(self.options, self.limit, id) {
                self.note_limit_refusal(&mut shared, cand.position, cand.t);
                shared.graph.incomplete = true;
                self.stopped.store(true, Ordering::Relaxed);
                break;
            }
            let made = made.ok_or("pending publication did not regenerate its state")?;
            let fp = made.fingerprint;
            if let Err(error) = self.store_late(&mut shared, writer, cand, made, true) {
                crate::observe::engine_event("pending_append_failed", || {
                    serde_json::json!({
                        "id": id, "state_rows": shared.graph.states.len(),
                        "parent_present": shared.graph.parents.get(id).ok().map(|row| row.flatten().is_some()),
                        "still_pending": self.seen.pending_parent(fp,cand.token).is_ok(),
                        "committed_before_failure": id-first
                    })
                });
                return Err(error);
            }
            self.next_id
                .store(shared.graph.states.len(), Ordering::Relaxed);
            if let Some(l) = &mut log {
                l.committed += 1;
            }
        }
        crate::observe::engine_event("pending_chunk_published", || {
            let stored = shared.graph.states.len() - first;
            serde_json::json!({
                "level": level, "first_id": first, "stored": stored,
                "last_committed": batch[..stored].last().map(|c|(c.position,c.t)),
                "first_unresolved": cutoff, "first_deferred_new": first_deferred
            })
        });
        if cutoff.is_some() && !self.stopped.load(Ordering::Relaxed) {
            let mut tickets: Vec<_> = batch.iter().map(|c| c.token).collect();
            tickets.sort_unstable();
            self.join_candidates(&mut shared, level)?;
            let mut files = self.seen_disk.files.lock_any();
            files
                .level
                .as_mut()
                .ok_or("mixed prefix lost its deferred candidates")?
                .prefix_tokens = tickets;
        }
        if let Some(l) = &mut log {
            l.reason = if self.stopped.load(Ordering::Relaxed) {
                "stopped"
            } else if cutoff.is_some() {
                "first_unresolved"
            } else {
                "all_published"
            };
        }
        Ok(())
    }
}
