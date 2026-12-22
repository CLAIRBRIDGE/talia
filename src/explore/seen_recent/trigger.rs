use super::*;
use crate::explore::worker_panic::LockAny;

pub(super) fn reserve_margin(ceiling: usize, total: usize, before: Option<usize>) -> usize {
    match before {
        Some(before) => (ceiling / 32).max(total.saturating_sub(before).saturating_mul(2)),
        None => ceiling / 8,
    }
}

pub(super) fn reserve_due(current: usize, extra: usize, ceiling: usize, margin: usize) -> bool {
    current.saturating_add(extra).saturating_add(margin) > ceiling
}

impl<'model> Search<'_, 'model> {
    pub(in crate::explore) fn sweep_current_bytes(
        &self,
        shared: &Shared<'model>,
        pending_bytes: usize,
    ) -> usize {
        self.sweep_current_parts(shared, pending_bytes)
            .iter()
            .map(|(_, bytes)| bytes)
            .fold(0usize, |sum, bytes| sum.saturating_add(*bytes))
    }

    pub(in crate::explore) fn sweep_current_parts(
        &self,
        shared: &Shared<'model>,
        pending_bytes: usize,
    ) -> [(&'static str, usize); 11] {
        [
            (
                "parked_graph",
                memory::estimated_parked_graph_bytes(
                    &shared.graph,
                    self.seen,
                    shared.frontier_bytes,
                ),
            ),
            ("search", std::mem::size_of_val(self)),
            (
                "analysis",
                self.analysis
                    .get()
                    .map_or(0, dependencies::Analysis::owned_bytes),
            ),
            ("parked_evaluator", self.explorer.parked_evaluator_bytes()),
            ("labels", memory::worker_label_index_bytes(&shared.labels)),
            ("parked_vectors", shared.parked_vector_bytes()),
            ("parked_threads", memory::parked_thread_bytes()),
            ("flags", self.disk.flags_metadata_bytes()),
            (
                "symmetry",
                shared.graph.prepared_metadata.worker_symmetry_bytes,
            ),
            (
                "properties",
                shared.graph.prepared_metadata.worker_property_bytes,
            ),
            ("pending", pending_bytes),
        ]
    }

    fn sweep_extra_now(&self, shared: &Shared<'model>) -> usize {
        let entries = self.seen.recent_len();
        let key_bytes = self
            .seen
            .recent_bytes()
            .saturating_sub(entries.saturating_mul(16));
        let shape = SweepShape {
            entries,
            key_bytes,
            longest: (key_bytes / entries.max(1)).saturating_mul(2),
            part_entries: (entries / PARTITIONS).saturating_mul(2).saturating_add(1),
            part_key_bytes: (key_bytes / PARTITIONS).saturating_mul(2),
        };
        let (cap, run_growth) = {
            let files = self.seen_disk.files.lock_any();
            (files.cap, files.runs_growth_reserve())
        };
        let folder_len = shared
            .graph
            .spill
            .as_ref()
            .map_or(0, |spill| spill.path.as_os_str().len());
        let retained = retained_bound(shape, cap, self.options.recent_states.is_none());
        exact_sweep_extra(shape, folder_len, run_growth, retained)
    }

    pub(super) fn sweep_due_by_reserve(&self, shared: &Shared<'model>) -> bool {
        let Some(ceiling) = self.sweep_ceiling.filter(|&bytes| bytes != 0) else {
            return false;
        };
        if !self.seen.is_exact() || !self.options.seen_disk_possible() {
            return false;
        }
        let r_bytes = self.seen.recent_bytes();
        if r_bytes < ceiling / 64 {
            return false;
        }
        let pending = self.seen_disk.files.lock_any().pending_memory_bytes();
        let total = self
            .sweep_current_bytes(shared, pending)
            .saturating_add(self.sweep_extra_now(shared));
        let before = self.seen.sweep_history.swap(total);
        let margin = reserve_margin(ceiling, total, before);
        reserve_due(total, 0, ceiling, margin)
    }
}
