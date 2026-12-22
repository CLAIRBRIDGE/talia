use super::*;

pub(in crate::explore) fn shared_graph_options(options: &Options, graph_count: usize) -> Options {
    let graph_count = graph_count.max(1);
    let mut shared = options.clone();
    shared.disk_limit_bytes = options
        .disk_limit_bytes
        .map(|limit| limit / graph_count as u64);
    shared
}

pub(in crate::explore) fn switched_arena(disabled: DisabledOptimizations) -> ValueArena {
    let mut arena = ValueArena::default();
    arena.set_constructor_cache_enabled(!disabled.constructor_cache);
    arena.set_intern_front_enabled(!disabled.intern_front);
    arena
}

pub(in crate::explore) fn apply_switches(
    explorer: &mut Explorer<'_>,
    disabled: DisabledOptimizations,
) {
    explorer.no_memo = disabled.memo;
    explorer.no_check_skip = disabled.check_skip;
    explorer.no_singleton_union = disabled.singleton_union;
    explorer.no_decode_arrays = disabled.decode_arrays;
    explorer.no_action_buffers = disabled.action_buffers;
    explorer.no_case_slots = disabled.case_slots;
    explorer.no_operand_fusion = disabled.operand_fusion;
    explorer.no_invariant_memo = disabled.invariant_memo;
    explorer.no_guard_lease = disabled.guard_lease;
    explorer.no_classification_cache = disabled.classification_cache;
    explorer.constants.derived.set_single(disabled.derived_pair);
    if disabled.case_slots || disabled.operand_fusion {
        explorer.compiled = compiled_eval::compile(explorer);
    }
    explorer.no_tuple_membership = disabled.tuple_membership;
    explorer.no_tableau_merge = disabled.tableau_merge;
    explorer.no_tableau_memo = disabled.tableau_memo;
    explorer.no_liveness_search = disabled.liveness_search;
    explorer.no_dynamic_expansion = disabled.dynamic_expansion;
    explorer.no_read_owned = disabled.read_owned;
    if disabled.guard_cache {
        explorer.action_cache.disable_guards();
    }
    if disabled.write_cache {
        explorer.action_cache.disable();
    }
}
