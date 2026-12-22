use super::*;

#[derive(Clone, Debug)]
pub struct Options {
    pub budget: Option<Arc<crate::budget::Budget>>,
    pub graph: bool,
    pub graph_limit: Option<usize>,
    pub workers: usize,
    pub visited_shards: Option<usize>,
    pub recent_states: Option<usize>,
    pub seen_filter_entries: Option<usize>,
    pub seen_filter_direct: bool,
    pub disabled_optimizations: DisabledOptimizations,
    pub deterministic: bool,
    pub fingerprint: bool,
    pub stop_at_first: bool,
    pub direct_io: bool,
    #[cfg(test)]
    pub cancel_claim_at: Option<std::sync::Arc<std::sync::atomic::AtomicUsize>>,
    pub tlc_parity: bool,
    pub repeatable_numbering: bool,
    pub memory_limit_mb: Option<usize>,
    pub memory_stop_mb: Option<usize>,
    pub disk_limit_bytes: Option<u64>,
    pub spill_directory: Option<PathBuf>,
    pub simulation: Option<SimulationOptions>,
    pub timeout: Option<Duration>,
    pub probe_proved_safe_views: bool,
    pub optimize: OptimizeMode,
    #[cfg(test)]
    pub skip_view_probe: bool,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DisabledOptimizations {
    pub singleton_union: bool,
    pub action_buffers: bool,
    pub decode_arrays: bool,
    pub liveness_reserve: bool,
    pub liveness_product: bool,
    pub case_slots: bool,
    pub liveness_poll: bool,
    pub tableau_merge: bool,
    pub tableau_memo: bool,
    pub read_owned: bool,
    pub dynamic_expansion: bool,
    pub tuple_membership: bool,
    pub visited_entry: bool,
    pub guard_cache: bool,
    pub write_cache: bool,
    pub constructor_cache: bool,
    pub spill_io: bool,
    pub check_skip: bool,
    pub parallel_init: bool,
    pub parallel_publish: bool,
    pub memo: bool,
    pub operand_fusion: bool,
    pub frontier_values: bool,
    pub derived_pair: bool,
    pub invariant_memo: bool,
    pub intern_front: bool,
    pub guard_lease: bool,
    pub classification_cache: bool,
    pub frontier_order: bool,
    pub worker_pool: bool,
    pub dense_seen: bool,
    pub incremental_state_encoding: bool,
    pub level_disk: bool,
    pub level_block_compression: bool,
    pub liveness_search: bool,
    pub direct_io: bool,
    pub batch_publication: bool,
    pub symmetry_prune: bool,
    pub ordered_frontier_disk: bool,
    pub seen_disk: bool,
    pub wide_field_cache: bool,
    pub row_slabs: bool,
    pub join_trim: bool,
    pub arena_cap: bool,
    pub worker_timers: bool,
    pub arena_per_worker: bool,
    pub malloc_thresholds: bool,
    pub trim_watch: bool,
    pub sweep_ceiling: bool,
    pub recent_budget: bool,
    pub recent_cache: bool,
    pub candidate_dedupe: bool,
    pub seen_filter_direct: bool,
    pub ram_levels: bool,
    pub edge_ids_at_once: bool,
    pub deterministic_at_once: bool,
    pub nofile_budget: bool,
    pub spare_move: bool,
    pub entry_id_charge: bool,
    pub ram_budget_gate: bool,
    pub edge_log_cache: bool,
}

impl DisabledOptimizations {
    pub fn all() -> Self {
        Self {
            singleton_union: true,
            action_buffers: true,
            decode_arrays: true,
            liveness_reserve: true,
            liveness_product: true,
            case_slots: true,
            liveness_poll: true,
            tableau_merge: true,
            tableau_memo: true,
            read_owned: true,
            dynamic_expansion: true,
            tuple_membership: true,
            visited_entry: true,
            guard_cache: true,
            write_cache: true,
            constructor_cache: true,
            spill_io: true,
            check_skip: true,
            parallel_init: true,
            parallel_publish: true,
            memo: true,
            operand_fusion: true,
            frontier_values: true,
            derived_pair: true,
            invariant_memo: true,
            intern_front: true,
            guard_lease: true,
            classification_cache: true,
            frontier_order: true,
            worker_pool: true,
            dense_seen: true,
            incremental_state_encoding: true,
            level_disk: true,
            level_block_compression: true,
            liveness_search: true,
            direct_io: true,
            batch_publication: true,
            symmetry_prune: true,
            ordered_frontier_disk: true,
            seen_disk: true,
            wide_field_cache: true,
            row_slabs: true,
            join_trim: true,
            arena_cap: true,
            worker_timers: true,
            arena_per_worker: true,
            malloc_thresholds: true,
            trim_watch: true,
            sweep_ceiling: true,
            recent_budget: true,
            recent_cache: true,
            candidate_dedupe: true,
            seen_filter_direct: true,
            ram_levels: true,
            edge_ids_at_once: true,
            deterministic_at_once: true,
            nofile_budget: true,
            spare_move: true,
            entry_id_charge: true,
            ram_budget_gate: true,
            edge_log_cache: true,
        }
    }
}

impl Options {
    pub(super) fn seen_disk_possible(&self) -> bool {
        !self.disabled_optimizations.level_disk && !self.disabled_optimizations.seen_disk
    }
}

pub(super) fn checks_liveness(job: &Job) -> bool {
    job.kind == "temporal"
        || job
            .refinement
            .as_ref()
            .is_some_and(|refinement| !refinement.fairness.is_empty())
}

pub fn edge_data_reason(checked: &Checked, jobs: &[Job], graph: bool) -> Option<String> {
    if graph {
        return Some("--graph keeps the edges of the graph".to_string());
    }
    let names = &checked.names;
    if let Some(job) = jobs.iter().find(|job| checks_liveness(job)) {
        return Some(format!("{} checks liveness", names.display(&job.property)));
    }
    jobs.iter().find_map(|job| {
        let view = crate::check::spec_view_safety(checked, &job.spec)?;
        (!view.proved_safe()).then(|| {
            format!(
                "view {} is not proved safe, and its witness search reads the edges",
                names.display(&view.view)
            )
        })
    })
}

pub fn exact_states_reason(checked: &Checked, jobs: &[Job]) -> Option<String> {
    let names = &checked.names;
    if let Some(job) = jobs.iter().find(|job| checks_liveness(job)) {
        return Some(format!(
            "full states, no fingerprints: {} checks liveness, which reads every state again \
             after the search",
            names.display(&job.property)
        ));
    }
    jobs.iter().find_map(|job| {
        let view = crate::check::spec_view_safety(checked, &job.spec)?;
        (!view.proved_safe()).then(|| {
            format!(
                "full states, no fingerprints: view {} is not proved safe, and its witness \
                 search compares full states",
                names.display(&view.view)
            )
        })
    })
}

pub fn seen_mode(exact: bool, checked: &Checked, jobs: &[Job]) -> (bool, Option<String>) {
    if exact {
        return (false, None);
    }
    match exact_states_reason(checked, jobs) {
        Some(reason) => (false, Some(reason)),
        None => (true, None),
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum OptimizeMode {
    #[default]
    Auto,
    Off,
}

#[derive(Clone, Debug)]
pub struct SimulationOptions {
    pub behaviors: usize,
    pub depth: usize,
    pub seed: u64,
}

impl Default for Options {
    fn default() -> Self {
        Self {
            budget: None,
            graph: false,
            graph_limit: Some(crate::budget::GRAPH_JSON_LIMIT),
            workers: thread::available_parallelism().map_or(1, usize::from),
            visited_shards: None,
            recent_states: None,
            seen_filter_entries: None,
            seen_filter_direct: false,
            disabled_optimizations: DisabledOptimizations::default(),
            deterministic: false,
            fingerprint: false,
            stop_at_first: false,
            direct_io: false,
            #[cfg(test)]
            cancel_claim_at: None,
            tlc_parity: false,
            repeatable_numbering: false,
            memory_limit_mb: None,
            memory_stop_mb: None,
            disk_limit_bytes: None,
            spill_directory: None,
            simulation: None,
            timeout: None,
            probe_proved_safe_views: false,
            optimize: OptimizeMode::Auto,
            #[cfg(test)]
            skip_view_probe: false,
        }
    }
}
