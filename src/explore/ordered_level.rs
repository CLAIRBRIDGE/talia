use super::*;

pub(super) struct Level<'a> {
    pub retained: memory::FrontierBytes,
    pub next_frontier: Vec<(usize, EncodedState)>,
    pub predecessors: HashMap<usize, State<'a>>,
    pub level_edges: transition_counts::Counts,
    pub fairness_cache: fairness_cache::Successors,
    pub source_end: usize,
}

impl<'a> Level<'a> {
    pub fn new(
        frontier: &Vec<(usize, EncodedState)>,
        graph: &Graph<'a>,
        memory_limit: Option<usize>,
        needs_edges: bool,
    ) -> Self {
        Self {
            retained: ordered_memory::frontier_bytes(frontier, &graph.states),
            next_frontier: Vec::new(),
            predecessors: HashMap::default(),
            level_edges: transition_counts::Counts::new(needs_edges),
            fairness_cache: fairness_cache::Successors::new(memory_limit),
            source_end: graph.states.len(),
        }
    }
}

pub(super) fn sources<'f>(
    frontier: &'f [(usize, EncodedState)],
    range: std::ops::Range<usize>,
    retained: &mut memory::FrontierBytes,
) -> HashMap<usize, &'f EncodedState> {
    let sources: HashMap<_, _> = frontier[range]
        .iter()
        .map(|(id, state)| (*id, state))
        .collect();
    if let Some(split) = &mut retained.ordered {
        split.source_map(sources.capacity());
    }
    sources
}

pub(super) fn release_sources(
    frontier: &mut Arc<Vec<(usize, EncodedState)>>,
    range: std::ops::Range<usize>,
    states: &StateTable,
    retained: &mut memory::FrontierBytes,
) -> usize {
    let level = Arc::get_mut(frontier).expect("ordered workers retained the level");
    let (mut freed, mut shared, mut kept) = (0, 0, 0);
    for (id, state) in &mut level[range.clone()] {
        let block = state.block_bytes();
        if states.row(*id).is_some_and(|row| row.shares_block(state)) {
            shared += block;
        }
        freed += block;
        *state = EncodedState::Inline {
            len: 0,
            bytes: [0; INLINE_STATE_BYTES],
        };
        kept += state.allocated_bytes();
    }
    retained.total = retained.total.saturating_sub(freed);
    retained.shared = retained.shared.saturating_sub(shared);
    if let Some(split) = &mut retained.ordered {
        split.released(range, freed, kept);
    }
    freed
}

pub(super) fn deterministic_turned_it_off(options: &Options, step_properties: bool) -> bool {
    options.deterministic
        && enabled(
            &Options {
                deterministic: false,
                ..options.clone()
            },
            step_properties,
        )
}

pub(super) fn enabled(options: &Options, step_properties: bool) -> bool {
    !options.disabled_optimizations.batch_publication
        && !options.deterministic
        && !options.tlc_parity
        && !options.stop_at_first
        && !step_properties
        && !options.graph
}

pub(super) fn stopped(graph: &Graph<'_>, stop_now: bool) -> bool {
    graph.incomplete
        || graph.timed_out
        || graph.interrupted
        || graph.error.is_some()
        || graph.stopped_job.is_some()
        || stop_now
}

pub(super) fn release_batch(
    predecessors: &mut HashMap<usize, State<'_>>,
    edges: &mut transition_counts::Counts,
    note_lengths: bool,
) {
    if note_lengths {
        note_caches(predecessors, edges);
    }
    predecessors.clear();
    edges.clear();
    if note_lengths {
        crate::observe::engine_event(
            "ordered_batch_cleared",
            || serde_json::json!({ "predecessors": predecessors.len(), "level_edges": edges.len() }),
        );
    }
}

pub(super) fn note_caches(
    predecessors: &HashMap<usize, State<'_>>,
    edges: &transition_counts::Counts,
) {
    crate::observe::engine_event(
        "ordered_publication_caches",
        || serde_json::json!({ "predecessors": predecessors.len(), "level_edges": edges.len() }),
    );
}

#[allow(clippy::too_many_arguments)]
pub(super) fn expand<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    frontier: &Arc<Vec<(usize, EncodedState)>>,
    range: std::ops::Range<usize>,
    spec: &str,
    action_stopped: &HashSet<usize>,
    options: &Options,
    deadline: Option<Instant>,
    transient_limit: Option<usize>,
    pool: &mut expansion::WorkerPool<'a>,
    seen: &Visited,
    symmetry: Option<&SymmetryGroup>,
    batch_publication: bool,
    test_events: bool,
) -> ExpandedLevel<'a> {
    if batch_publication || test_events {
        crate::observe::engine_event("ordered_expansion", || {
            serde_json::json!({
                "start": range.start,
                "end": range.end,
                "batch_publication": batch_publication,
            })
        });
    }
    if batch_publication {
        expansion::expand_batch_with_pool(
            explorer,
            scenario,
            frontier,
            range,
            spec,
            action_stopped,
            options.workers,
            deadline,
            transient_limit,
            pool,
            seen,
            symmetry,
        )
    } else {
        expansion::expand_level_with_pool(
            explorer,
            scenario,
            frontier,
            spec,
            action_stopped,
            options.workers,
            deadline,
            transient_limit,
            pool,
            seen,
            symmetry,
        )
    }
}

pub(super) fn end_liveness_level(
    explorer: &Explorer<'_>,
    graph: &mut Graph<'_>,
    watch: search_lifecycle::Watch<'_, '_>,
    (end, last): (usize, bool),
    seams: &ordered_test::Seams,
) {
    if !search_setup::seals_log(graph) {
        return;
    }
    seams.level_end_started();
    let deadline = graph.deadline;
    let stop = || seams.level_end_poll() || watch.due(deadline);
    if graph.liveness_level_end(end, &stop) {
        record_cut(explorer, graph, watch, seams, "level_end", last);
    }
}

fn record_cut(
    explorer: &Explorer<'_>,
    graph: &mut Graph<'_>,
    watch: search_lifecycle::Watch<'_, '_>,
    seams: &ordered_test::Seams,
    point: &str,
    complete: bool,
) {
    seams.stop(
        explorer,
        graph,
        watch.options,
        watch.started,
        watch.limit,
        point,
    );
    watch.record(graph);
    graph.liveness_cut = complete;
    debug_assert!(
        !graph.liveness_cut || stopped(graph, false),
        "a cut of the liveness facts records a stop"
    );
}

#[allow(clippy::too_many_arguments)]
pub(super) fn finish_run<'a>(
    explorer: &Explorer<'a>,
    graph: &mut Graph<'a>,
    seen: &Visited,
    frontier: &[(usize, EncodedState)],
    memory_limit: Option<usize>,
    needs_liveness: bool,
    phases: Option<(Duration, Duration)>,
    watch: search_lifecycle::Watch<'_, '_>,
    seams: &ordered_test::Seams,
) {
    if let Some((expansion_time, publication_time)) = phases {
        crate::observe::engine_event("phases", || {
            serde_json::json!({
                "expansion_ms": crate::observe::ms(expansion_time),
                "publication_ms": crate::observe::ms(publication_time),
            })
        });
    }
    let held = |graph: &Graph<'a>| search_lifecycle::frontier_bytes(frontier, &graph.states);
    search_lifecycle::note_memory_stop(graph, seen, search_lifecycle::Moved::default(), held);
    memory::print_memory_event(graph, seen, Default::default(), memory_limit);
    let deadline = graph.deadline;
    let stop = || seams.finish_poll() || watch.due(deadline);
    if search_setup::finish(explorer, graph, needs_liveness, &stop) {
        record_cut(explorer, graph, watch, seams, "finish", frontier.is_empty());
    }
}

pub(super) fn start_run(explorer: &Explorer<'_>, options: &Options, parallel: bool) {
    memory::observation::reset_collection();
    crate::spec_trace::spec_run!(
        workers = options.workers,
        worker_pool = true,
        epoch = explorer.arena.current_epoch(),
        entry_lookup = !options.disabled_optimizations.visited_entry,
        ordered = true,
        arrival_order = true,
        dynamic = !explorer.no_dynamic_expansion,
        parallel = parallel,
    );
    let _ = (explorer, options, parallel);
}

pub(super) fn prepare<'a, const PARALLEL: bool>(
    explorer: &Explorer<'a>,
    scenario: &str,
    candidates: &mut Vec<(usize, successor::Successor<'a>)>,
    frontier: &HashMap<usize, &EncodedState>,
    shared_frontier: &Arc<Vec<(usize, EncodedState)>>,
    conditions: &[liveness::FairCondition<'a>],
    options: &Options,
    memory_limit: Option<usize>,
    (deadline, started, limit): (Option<Instant>, Instant, Option<ExploreLimit<'_>>),
    pool: Option<&mut publication_pool::Pool<'a>>,
) -> Option<Vec<parallel_publication::Prepared<'a>>> {
    if !PARALLEL {
        return None;
    }
    parallel_publication::prepare(
        explorer,
        scenario,
        candidates,
        frontier,
        shared_frontier,
        conditions,
        options,
        memory_limit,
        deadline,
        started,
        limit,
        pool,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn order<'a>(
    graph: &mut Graph<'a>,
    options: &Options,
    seen: &Visited,
    uses_keys: bool,
    memory_limit: Option<usize>,
    retained: &mut memory::FrontierBytes,
    batch_publication: bool,
    candidates: Vec<(usize, successor::Successor<'a>)>,
) -> Result<Vec<(usize, successor::Successor<'a>)>, String> {
    retained.total += candidates
        .iter()
        .map(|(_, successor)| search_lifecycle::candidate_bytes(successor))
        .sum::<usize>();
    if let Some(split) = &mut retained.ordered {
        split.candidates(&candidates);
    }
    search_lifecycle::maybe_spill(graph, options, seen, uses_keys, memory_limit, *retained, 0)?;
    if batch_publication {
        memory::print_memory_event(graph, seen, *retained, memory_limit);
    }
    Ok(candidates)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{backend, check, parser};

    #[test]
    fn source_witness_stops_the_ordered_level() {
        let source = "state n: Int\ninit { n = 0 }\naction stay { next {} }\nstep { stay }\nreach found { n == 0 }\nspec main {}\n";
        let checked = check::check(parser::parse("source-stop.tal", source).unwrap()).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        let arena = ValueArena::default();
        let explorer = Explorer::new(&compilation.source, &checked, &arena);
        let mut graph = explore_graph(
            &explorer,
            "main",
            &compilation.artifacts.jobs,
            None,
            None,
            &Options::default(),
        );
        assert!(!stopped(&graph, false));
        graph.stopped_job = Some(("found".into(), "main".into()));
        assert!(stopped(&graph, false));
    }
}
