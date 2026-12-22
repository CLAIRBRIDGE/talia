use super::*;
use crate::explore::worker_panic::LockAny;
use crate::spec_trace::spec_step;
use disk::WorkerTimes;
use frontier::LevelEntry;
use std::sync::atomic::{AtomicU64, AtomicUsize};

#[path = "worker_checks.rs"]
mod checks;
#[path = "worker_discovery.rs"]
pub(super) mod discovery;
#[path = "worker_disk.rs"]
mod disk;
#[path = "worker_expand.rs"]
mod expand;
#[path = "worker_frontier.rs"]
mod frontier;
#[path = "worker_initial.rs"]
mod initial;
#[path = "worker_levels.rs"]
mod levels;
#[path = "worker_live.rs"]
mod live;
#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
pub(in crate::explore) use live::stop_atoms_for_test;
#[path = "cut_parts.rs"]
mod cut_parts;
#[path = "error_place.rs"]
mod error_place;
#[cfg(feature = "native")]
#[path = "worker_pool.rs"]
mod pool;
#[path = "worker_ram.rs"]
mod ram;
#[path = "renumber.rs"]
mod renumber;
#[path = "renumber_cut.rs"]
mod renumber_cut;
#[cfg(test)]
#[path = "renumber_cut_tests.rs"]
mod renumber_cut_tests;
#[path = "renumber_margin.rs"]
mod renumber_margin;
#[path = "renumber_view.rs"]
mod renumber_view;
#[path = "seen_disk.rs"]
mod seen;
#[path = "worker_spill.rs"]
mod spill;
#[path = "stop_trace.rs"]
pub(super) mod stop_trace;
#[path = "worker_store.rs"]
mod storage;
#[path = "worker_successor.rs"]
mod successor;

#[derive(Default)]
struct WorkerScratch<'a> {
    transitions: Vec<Transition<'a>>,
    destinations: Vec<u128>,
    exact_destinations: Vec<(u128, EncodedState)>,
    bytes: Vec<u8>,
    encoding_memo: Option<encoding::parts::Memo>,
    encoding_deferred: bool,
}

struct PendingState {
    captured: Option<EncodedState>,
    id: usize,
    state: Row,
    key: Option<EncodedState>,
    parent: Parent,
    claim: Option<Arc<visited::SeenEntry>>,
    fingerprint: Fingerprint,
    shared: usize,
    idx: u32,
}

#[derive(Default)]
struct WorkerStore<'a> {
    states: Vec<PendingState>,
    labels: Vec<TransitionLabel<'a>>,
    label_ids: HashMap<TransitionLabel<'a>, u32>,
    label_memo: HashMap<u64, u32>,
    action_stopped: Vec<usize>,
    constraint_stopped: Vec<usize>,
    constraint_failures: Vec<(usize, String)>,
    candidates: seen::Buffers,
    recent_age_pending: u64,
    edges: seen::EdgeBuffers,
    at_once: Vec<live::AtOnceEdge>,
    better: Vec<renumber::Better>,
    view_better: Vec<renumber_view::ViewBetter>,
    tally: renumber_cut::WorkerTally,
    fair_cache: Option<fairness_cache::Successors>,
    times: disk::WorkerTimes,
}

type FrontierEntry<'a> = (usize, EncodedState, Option<State<'a>>);

struct LevelWork<'a> {
    reverse_parents: Option<Box<reverse_parents::ReverseParents>>,
    filter: Option<seen::ChunkFilter>,
    frontier: Vec<LevelEntry<'a>>,
    cursor: AtomicUsize,
    spill_requested: AtomicBool,
    base: usize,
    #[cfg(test)]
    join_after: Option<usize>,
}

impl<'a> LevelWork<'a> {
    fn new(frontier: Vec<LevelEntry<'a>>) -> Self {
        Self {
            reverse_parents: None,
            filter: None,
            frontier,
            cursor: AtomicUsize::new(0),
            spill_requested: AtomicBool::new(false),
            base: 0,
            #[cfg(test)]
            join_after: None,
        }
    }
}

#[path = "worker_reverse_parents.rs"]
mod reverse_parents;

struct Shared<'a> {
    graph: Graph<'a>,
    labels: HashMap<TransitionLabel<'a>, u32>,
    next: Vec<LevelEntry<'a>>,
    next_parts: Vec<Vec<FrontierEntry<'a>>>,
    frontier_bytes: memory::FrontierBytes,
    worker_pending: Vec<Vec<PendingState>>,
    candidate_parts: Vec<seen::Buffers>,
    candidate_guesses: u64,
    at_once_edges: Vec<live::AtOnceEdge>,
    joined: renumber::Joined,
}

impl Shared<'_> {
    fn parked_vector_bytes(&self) -> usize {
        fn slots<T>(v: &Vec<T>) -> usize {
            v.capacity().saturating_mul(std::mem::size_of::<T>())
        }
        slots(&self.next)
            .saturating_add(slots(&self.next_parts))
            .saturating_add(slots(&self.worker_pending))
            .saturating_add(slots(&self.candidate_parts))
    }
}

struct Search<'a, 'model> {
    explorer: &'a Explorer<'model>,
    scenario: &'a str,
    jobs: &'a [Job],
    spec: &'a str,
    symmetry: Option<&'a SymmetryGroup>,
    limit: Option<ExploreLimit<'a>>,
    options: &'a Options,
    started: Instant,
    deadline: Option<Instant>,
    properties: &'a [(String, String, ExprId)],
    step_properties: &'a [(String, ExprId, bool)],
    seen: &'a Visited,
    uses_keys: bool,
    has_constraints: bool,
    has_action_constraints: bool,
    classifies: bool,
    memory_limit: Option<usize>,
    sweep_ceiling: Option<usize>,
    stopped: AtomicBool,
    error_place: AtomicU64,
    keep_values: AtomicBool,
    next_id: AtomicUsize,
    disk: disk::DiskLevels,
    seen_disk: seen::SeenDisk,
    analysis: std::sync::OnceLock<dependencies::Analysis>,
    check_counts: [AtomicU64; 2],
    shared: Mutex<Shared<'model>>,
    edges: Option<live::EdgeHooks<'model>>,
    at_once: bool,
    renum: Option<renumber::LevelKeys>,
}

pub(super) fn run<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    jobs: &[Job],
    symmetry: Option<&SymmetryGroup>,
    limit: Option<ExploreLimit<'_>>,
    options: &Options,
    started: Instant,
    prepared: search_setup::Prepared<'a>,
) -> Graph<'a> {
    #[cfg(feature = "native")]
    crate::memory::set_stop_ledger(memory::observation::stop_fields);
    let search_setup::Prepared {
        mut graph,
        initial_frontier,
        seen,
        property_expressions,
        step_property_expressions,
        uses_keys,
        has_constraints,
        needs_liveness,
        fairness_conditions,
        has_view,
        initial_ids,
        ..
    } = prepared;
    if search_lifecycle::state_limit_reached(limit, graph.states.len()) {
        graph.incomplete = true;
        return graph;
    }
    let edges = live::EdgeHooks::new(
        explorer,
        &mut graph,
        &jobs[0].spec,
        scenario,
        needs_liveness,
        fairness_conditions,
        has_view,
        symmetry.is_some(),
        options,
    );
    let search = Search {
        explorer,
        scenario,
        jobs,
        spec: &jobs[0].spec,
        symmetry,
        limit,
        options,
        started,
        deadline: graph.deadline,
        properties: &property_expressions,
        step_properties: &step_property_expressions,
        seen: &seen,
        uses_keys,
        has_constraints,
        has_action_constraints: !explorer.spec_clauses(&jobs[0].spec).1.is_empty(),
        classifies: {
            let (constraints, _, view) = explorer.spec_clauses(&jobs[0].spec);
            !constraints.is_empty() || view.is_some() || symmetry.is_some()
        },
        memory_limit: search_lifecycle::memory_limit(options),
        sweep_ceiling: search_lifecycle::sweep_ceiling(options),
        stopped: AtomicBool::new(false),
        error_place: AtomicU64::new(u64::MAX),
        keep_values: AtomicBool::new(!options.disabled_optimizations.frontier_values),
        next_id: AtomicUsize::new(graph.states.len()),
        disk: Default::default(),
        seen_disk: Default::default(),
        analysis: Default::default(),
        at_once: prepared.at_once && edges.as_ref().is_some_and(live::EdgeHooks::at_once_ok),
        renum: renumber::route(
            options,
            (prepared.at_once && edges.as_ref().is_some_and(live::EdgeHooks::at_once_ok))
                || (edges.is_none()
                    && optimize::sorted_reason(options, false).is_none()
                    && super::at_once_engine(options, false)),
            edges.as_ref().is_some_and(live::EdgeHooks::view_witness_on),
        )
        .then(renumber::LevelKeys::new),
        edges,
        check_counts: std::array::from_fn(|_| AtomicU64::new(0)),
        shared: Mutex::new(Shared {
            graph,
            labels: HashMap::default(),
            next: Vec::new(),
            next_parts: Vec::new(),
            frontier_bytes: memory::FrontierBytes::default(),
            worker_pending: Vec::new(),
            candidate_parts: Vec::new(),
            candidate_guesses: 0,
            at_once_edges: Vec::new(),
            joined: Default::default(),
        }),
    };
    {
        let mut shared = search.shared.lock_any();
        shared.frontier_bytes =
            search_lifecycle::frontier_bytes(&initial_frontier, &shared.graph.states);
        if let Err(error) = search.maybe_spill(&mut shared, None, false) {
            shared.graph.error = Some(engine_error(explorer, error));
            search.stopped.store(true, Ordering::Relaxed);
        }
        if let Some(refused) = seen::settings::fp_bits_refused(search.seen.is_exact()) {
            shared
                .graph
                .error
                .get_or_insert(engine_error(explorer, refused));
            search.stopped.store(true, Ordering::Relaxed);
        }
    }
    let initial_stopped = initial::check(&search, &initial_frontier);
    search.start_discovery(
        &mut search.shared.lock_any(),
        initial_ids,
        &initial_frontier,
    );
    let frontier: Vec<LevelEntry<'a>> = initial_frontier
        .into_iter()
        .filter(|(id, _)| !initial_stopped.contains(id))
        .map(|(id, encoded)| LevelEntry::new((id, encoded, None)))
        .collect();
    drop(initial_stopped);
    #[cfg(feature = "native")]
    {
        let panics = crate::panic_net::current().unwrap_or_default();
        let failure = std::sync::OnceLock::new();
        let expand = |work: &LevelWork<'a>| {
            if let Err(message) = crate::explore::worker_panic::guarded(
                &panics,
                "a native exploration worker",
                || search.expand_level(work),
            ) {
                search.stopped.store(true, Ordering::Relaxed);
                let _ = failure.set(message);
            }
        };
        crate::spec_trace::spec_run!(
            workers = options.workers,
            worker_pool = !options.disabled_optimizations.worker_pool,
            epoch = explorer.arena.current_epoch(),
            entry_lookup = !options.disabled_optimizations.visited_entry,
        );
        let levels = |run: &mut dyn FnMut(LevelWork<'a>, usize) -> LevelWork<'a>| {
            search.expand_levels(frontier, &mut |work, count| {
                let work = run(work, count);
                if let Some(message) = failure.get() {
                    std::panic::resume_unwind(Box::new(message.clone()));
                }
                work
            });
        };
        if options.workers > 1 && !options.disabled_optimizations.worker_pool {
            pool::expand_with_pool(options.workers, &seen, &expand, levels);
            spec_step!("scope_end");
        } else {
            levels(&mut |work, count| {
                pool::expand_in_new_threads(&work, count, &expand);
                work
            });
        }
        spec_step!(
            "worker_search_run_return",
            stopped = search.stopped.load(Ordering::Relaxed),
        );
        crate::observe::phase_trace::dump();
        search.finish_sorted_cut(&mut search.shared.lock_any());
    }
    #[cfg(not(feature = "native"))]
    search.expand_levels(frontier, &mut |work, _| {
        search.expand_level(&work);
        work
    });
    if explorer.diag_check_stats && stop_trace::on(&search) {
        stop_trace::counters_event();
    }
    if explorer.diag_check_stats {
        crate::observe::engine_event("checks", || {
            serde_json::json!({
                "skipped": search.check_counts[0].load(Ordering::Relaxed),
                "evaluated": search.check_counts[1].load(Ordering::Relaxed),
            })
        });
    }
    let edge_liveness = search
        .edges
        .as_ref()
        .is_some_and(live::EdgeHooks::needs_liveness);
    let moved = search_lifecycle::Moved {
        seen_set: Some(search.seen_disk.is_on()),
        levels: Some(search.disk.is_on()),
    };
    let Shared {
        mut graph,
        frontier_bytes,
        ..
    } = search.shared.into_inner().unwrap();
    search_lifecycle::note_memory_stop(&graph, &seen, moved, |_| frontier_bytes);
    memory::print_memory_event(&graph, &seen, Default::default(), search.memory_limit);
    seen::stop_for_test('F');
    let (options, started, limit) = (search.options, search.started, search.limit);
    let deadline = graph.deadline;
    let stop = move || search_lifecycle::stop_due(options, started, deadline, limit);
    if search_setup::finish(explorer, &mut graph, edge_liveness, &stop) {
        if !search_lifecycle::check_stop(&mut graph, options, started, limit, false) {
            graph.incomplete = true;
        }
        graph.liveness_cut = true;
    }
    graph
}

impl<'model> Search<'_, 'model> {
    fn fail_with_message(&self, message: String) {
        self.fail(engine_error(self.explorer, message));
    }

    fn fail(&self, error: RuntimeError) {
        self.fail_kind(error, stop_trace::ErrorKind::Other, None);
    }

    fn fail_kind(
        &self,
        error: RuntimeError,
        kind: stop_trace::ErrorKind,
        place: Option<(u32, u32)>,
    ) {
        if let Some(cause) = error.stop {
            cause.record(&mut self.shared.lock_any().graph);
            self.stopped.store(true, Ordering::Relaxed);
            return;
        }
        let text = stop_trace::on(self).then(|| error.to_string());
        let kept = {
            let mut shared = self.shared.lock_any();
            let kept = shared.graph.error.is_none();
            shared.graph.error.get_or_insert(error);
            kept
        };
        let set_stop = !self.stopped.swap(true, Ordering::Relaxed);
        if let Some(text) = text {
            stop_trace::error(kind, place, kept, set_stop, &text);
        }
    }

    fn stop_job(&self, graph: &mut Graph<'model>, job: &Job) {
        if search_lifecycle::stop_job(graph, self.options, job) {
            self.stopped.store(true, Ordering::Relaxed);
        }
    }
}
