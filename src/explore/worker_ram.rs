use super::*;
use crate::explore::worker_panic::LockAny;
use crate::spec_trace::spec_step;

fn test_join_position() -> Option<usize> {
    static POSITION: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    *POSITION.get_or_init(|| {
        crate::test_hook!("LEVEL_JOIN")
            .ok()
            .and_then(|value| value.parse().ok())
            .filter(|&position| position > 0)
    })
}

impl<'model> Search<'_, 'model> {
    pub(super) fn ram_join_due(&self, work: &LevelWork<'model>) -> bool {
        if self.renum.is_some() {
            self.note_skipped_join(work);
            return false;
        }
        if self.options.disabled_optimizations.level_disk
            || self.disk.is_on()
            || self.memory_limit.is_none()
        {
            return false;
        }
        if work.spill_requested.load(Ordering::Relaxed) {
            return true;
        }
        #[cfg(test)]
        if let Some(position) = work.join_after {
            let due = work.cursor.load(Ordering::Relaxed) >= position;
            work.spill_requested.store(due, Ordering::Relaxed);
            return due;
        }
        if let Some(position) = test_join_position() {
            return work.cursor.load(Ordering::Relaxed) >= position;
        }
        let due = match crate::memory::test_spill_states() {
            Some(states) => self.next_id.load(Ordering::Relaxed) >= states,
            None => {
                let merge = self.disk.predicted_merge_bytes(self.first_merge_cost());
                let tables = self.entry_tables_bytes();
                crate::memory::near_limit_with(merge)
                    || (tables > 0
                        && self.memory_limit.is_some_and(|limit| {
                            crate::memory::over_limit_with(merge + tables, limit as u64)
                        }))
            }
        };
        if due {
            work.spill_requested.store(true, Ordering::Relaxed);
        }
        due
    }

    fn note_skipped_join(&self, work: &LevelWork<'model>) {
        static LAST: std::sync::atomic::AtomicUsize =
            std::sync::atomic::AtomicUsize::new(usize::MAX);
        if !self.seen.diag
            || self.options.disabled_optimizations.level_disk
            || self.disk.is_on()
            || self.memory_limit.is_none()
        {
            return;
        }
        let merge = self.disk.predicted_merge_bytes(self.first_merge_cost());
        if !crate::memory::near_limit_with(merge) {
            return;
        }
        let level = work.frontier.len();
        if LAST.swap(level, Ordering::Relaxed) == level {
            return;
        }
        crate::observe::engine_event("spill_skipped_join", || {
            serde_json::json!({
                "level_width": level,
                "next_id": self.next_id.load(Ordering::Relaxed),
                "predicted_merge_bytes": merge,
                "resident": crate::memory::read_resident_bytes().unwrap_or(0),
                "spill_at": crate::memory::spill_point(),
                "limit": self.memory_limit,
                "would_spill_on_the_sorted_route": true,
            })
        });
    }

    pub(super) fn first_merge_cost(&self) -> usize {
        if self.seen.is_exact() { 170 } else { 32 }
    }

    pub(super) fn expand_ram_level(
        &self,
        mut frontier: Vec<LevelEntry<'model>>,
        level: usize,
        expand_parallel: &mut dyn FnMut(LevelWork<'model>, usize) -> LevelWork<'model>,
        merge_started: &mut Option<Instant>,
    ) -> Option<level_file::LevelFile> {
        let parity = (self.options.tlc_parity && (self.ram_phase() || self.renum.is_some()))
            .then(|| {
                let start = frontier.first_mut().map(|entry| entry.get().0);
                (start, self.shared.lock_any().graph.transitions)
            })
            .and_then(|(start, before)| start.map(|start| (start, before)));
        let mut base = 0;
        loop {
            let count = if self.ram_phase() {
                1
            } else {
                self.options.workers.min(frontier.len())
            };
            spec_step!(
                "pick_path",
                count = count,
                pool = self.options.workers > 1 && count > 1
            );
            let mut work = LevelWork::new(frontier);
            work.base = base;
            if self.options.workers > 1 && count > 1 {
                work = expand_parallel(work, count);
            } else {
                self.expand_level(&work);
                spec_step!("inline_level");
            }
            let taken = work.cursor.load(Ordering::Relaxed).min(work.frontier.len());
            base += taken;
            let spill_requested = work.spill_requested.load(Ordering::Relaxed);
            drop(work.frontier.drain(..taken));
            frontier = work.frontier;
            if frontier.is_empty() {
                frontier = Vec::new();
            }
            if frontier.is_empty()
                && let Some((start, before)) = parity
                && self.parity_stop(Some(start), before)
            {
                let mut shared = self.shared.lock_any();
                if self.renum.is_some() {
                    let mut pending = std::mem::take(&mut shared.worker_pending);
                    let mut parts = std::mem::take(&mut shared.next_parts);
                    let (first, count) = (
                        shared.graph.states.len(),
                        pending.iter().map(Vec::len).sum::<usize>(),
                    );
                    if count > 0
                        && let Err(error) =
                            self.renumber_level(&mut shared, &mut pending, &mut parts, first, count)
                    {
                        shared.graph.error.get_or_insert(error);
                    }
                    self.apply_records(&mut shared);
                    shared.joined.perm = None;
                    self.next_id.store(first, Ordering::Relaxed);
                    return None;
                }
                shared.worker_pending.clear();
                shared.next_parts.clear();
                return None;
            }
            spec_step!("worker_store_merge_states");
            *merge_started = self.seen.diag.then(Instant::now);
            let mut shared = self.shared.lock_any();
            let fit = !shared.worker_pending.is_empty() || !frontier.is_empty();
            let merged: usize = shared.worker_pending.iter().map(Vec::len).sum();
            if spill_requested && fit && self.keep_values.load(Ordering::Relaxed) {
                let shared = &mut *shared;
                let queued = frontier
                    .iter_mut()
                    .chain(&mut shared.next)
                    .map(LevelEntry::get);
                for (_, _, values) in queued.chain(shared.next_parts.iter_mut().flatten()) {
                    *values = None;
                }
            }
            let resident_before = crate::memory::read_resident_bytes();
            if let Err(error) = self.merge_states(&mut shared) {
                shared.graph.error.get_or_insert(error);
                self.stopped.store(true, Ordering::Relaxed);
                return None;
            }
            if self.renum.is_some() {
                self.apply_records(&mut shared);
            }
            self.disk.note_merge(
                merged,
                resident_before,
                crate::memory::read_resident_bytes(),
                self.memory_limit,
                self.first_merge_cost(),
            );
            self.disk
                .set_ram_gate(!self.options.disabled_optimizations.ram_budget_gate);
            let remaining = frontier.len();
            if !fit {
                return None;
            }
            let mut next = std::mem::take(&mut shared.next);
            let fitted = self.fit_frontiers(&mut shared, &mut frontier, &mut next, spill_requested);
            shared.next = next;
            if let Err(error) = fitted {
                shared
                    .graph
                    .error
                    .get_or_insert(engine_error(self.explorer, error));
                self.stopped.store(true, Ordering::Relaxed);
                return None;
            }
            if self.stop_with_shared(&mut shared) {
                return None;
            }
            if remaining == 0 {
                return None;
            }
            if shared.graph.spill.is_some() && !self.options.disabled_optimizations.level_disk {
                self.leave_ram_if_spilled(&mut shared);
                match self.level_to_disk(&mut shared, frontier, level) {
                    Ok(file) => {
                        crate::observe::engine_event("level_move", || {
                            serde_json::json!({
                                "level": level,
                                "expanded": taken,
                                "remaining": remaining,
                                "next": shared.next.len(),
                            })
                        });
                        return Some(file);
                    }
                    Err(error) => {
                        shared
                            .graph
                            .error
                            .get_or_insert(engine_error(self.explorer, error));
                        self.stopped.store(true, Ordering::Relaxed);
                        return None;
                    }
                }
            }
        }
    }
}
