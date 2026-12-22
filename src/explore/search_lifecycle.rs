use super::*;

#[inline(always)]
pub(super) fn memory_limit(options: &Options) -> Option<usize> {
    options
        .memory_limit_mb
        .map(|mb| mb.saturating_mul(1024 * 1024))
}

pub(super) fn sweep_ceiling(options: &Options) -> Option<usize> {
    let limit = memory_limit(options);
    if options.disabled_optimizations.sweep_ceiling || limit == Some(0) {
        return limit;
    }
    match (limit, options.memory_stop_mb) {
        (Some(limit), Some(stop_mb)) => Some(limit.max(stop_mb.saturating_mul(1024 * 1024))),
        _ => limit,
    }
}

#[inline(always)]
pub(super) fn state_limit_reached(limit: Option<ExploreLimit<'_>>, states: usize) -> bool {
    limit.is_some_and(|limit| states >= limit.max_states)
}

#[inline(always)]
pub(super) fn take_state(
    options: &Options,
    limit: Option<ExploreLimit<'_>>,
    states: usize,
) -> bool {
    !state_limit_reached(limit, states)
        && !options
            .budget
            .as_ref()
            .is_some_and(|budget| !budget.take_state())
}

#[inline(always)]
pub(super) fn stop_due(
    options: &Options,
    started: Instant,
    deadline: Option<Instant>,
    limit: Option<ExploreLimit<'_>>,
) -> bool {
    StopContext::new(options, started, limit)
        .cause(deadline, false)
        .is_some()
}

#[inline]
pub(super) fn poll_due() -> bool {
    thread_local! { static POLLS: std::cell::Cell<u32> = const { std::cell::Cell::new(0) }; }
    POLLS.with(|polls| {
        polls.set(polls.get().wrapping_add(1));
        polls.get() & 63 == 1
    })
}

#[inline(always)]
pub(super) fn check_stop(
    graph: &mut Graph<'_>,
    options: &Options,
    started: Instant,
    limit: Option<ExploreLimit<'_>>,
    check_states: bool,
) -> bool {
    let stop = StopContext::new(options, started, limit);
    if let Some(reason) = stop.cause(graph.deadline, false).or_else(|| {
        if check_states {
            stop.state_limit(graph.states.len())
        } else {
            None
        }
    }) {
        reason.record(graph);
        return true;
    }
    false
}

#[derive(Clone, Copy)]
pub(super) struct Watch<'o, 'l> {
    pub(super) options: &'o Options,
    pub(super) started: Instant,
    pub(super) limit: Option<ExploreLimit<'l>>,
}

impl Watch<'_, '_> {
    pub(super) fn due(&self, deadline: Option<Instant>) -> bool {
        stop_due(self.options, self.started, deadline, self.limit)
    }

    pub(super) fn record(&self, graph: &mut Graph<'_>) {
        if graph.incomplete
            || graph.timed_out
            || graph.interrupted
            || graph.error.is_some()
            || graph.stopped_job.is_some()
        {
            return;
        }
        if !check_stop(graph, self.options, self.started, self.limit, false) {
            graph.incomplete = true;
        }
    }
}

#[inline(always)]
pub(super) fn stop_job(graph: &mut Graph<'_>, options: &Options, job: &Job) -> bool {
    if let Some(reach) = job.names.indexed_reach_parent(&job.property)
        && job
            .names
            .indexed_reach_properties(reach, &job.scenario)
            .is_some_and(|parts| {
                parts
                    .iter()
                    .any(|part| !graph.properties.contains_key(part))
            })
    {
        return false;
    }
    if options.stop_at_first && graph.stopped_job.is_none() {
        graph.stopped_job = Some((job.property.clone(), job.spec.clone()));
        true
    } else {
        false
    }
}

#[inline(always)]
pub(super) fn parity_decided(
    explorer: &Explorer<'_>,
    graph: &Graph<'_>,
    options: &Options,
    spec: &str,
    level_start: usize,
) -> bool {
    options.tlc_parity
        && !options.graph
        && graph.deadlock.is_some_and(|state| state < level_start)
        && !allows_deadlock(explorer.checked, spec)
}

/// The caller must join all workers and drop the previous level's temporary Values.
#[inline(always)]
#[track_caller]
pub(super) unsafe fn collect_level_garbage<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    fairness: &[liveness::FairCondition<'a>],
) {
    unsafe {
        explorer.collect_value_garbage(graph, fairness);
    }
}

/// As `collect_level_garbage`; the kept frontier values in `roots` survive, and so do the arguments of the
/// fair conditions in `fairness`: the worker route holds them for the whole search (`Search::fairness_roots`) and
/// reads them at every edge, and they are fresh arena values that nothing else roots.
#[inline(always)]
#[track_caller]
pub(super) unsafe fn collect_level_garbage_with_roots<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    fairness: &[liveness::FairCondition<'a>],
    roots: &[&State<'a>],
) {
    crate::phase_span!(GC);
    unsafe {
        explorer.collect_value_garbage_with_roots(graph, fairness, roots);
    }
}

#[inline(always)]
pub(super) fn frontier_bytes(
    frontier: &[(usize, EncodedState)],
    states: &StateTable,
) -> memory::FrontierBytes {
    let mut bytes = memory::FrontierBytes::default();
    for (id, state) in frontier {
        bytes.push(state, states.row(*id));
    }
    bytes
}

#[inline(always)]
pub(super) fn candidate_bytes(successor: &successor::Successor<'_>) -> usize {
    let (key, encoded) = (&successor.key, &successor.encoded);
    let one_block = key.shares_block(encoded);
    let state_block = if successor.held && one_block {
        0
    } else {
        encoded.block_bytes()
    };
    let key_block = if successor.held || one_block {
        0
    } else {
        key.block_bytes()
    };
    2 * std::mem::size_of::<EncodedState>()
        + state_block
        + key_block
        + std::mem::size_of_val(&successor.transition)
        + successor.transition.successor.0.capacity() * std::mem::size_of::<Value<'_>>()
}

#[inline(always)]
pub(super) fn maybe_spill(
    graph: &mut Graph<'_>,
    options: &Options,
    seen: &Visited,
    uses_keys: bool,
    memory_limit: Option<usize>,
    retained: memory::FrontierBytes,
    extra: usize,
) -> Result<bool, String> {
    spill_over(
        graph,
        options,
        seen,
        uses_keys,
        memory_limit,
        retained,
        |graph| estimated_graph_bytes(graph, seen, retained).saturating_add(extra),
    )
}

#[inline(always)]
pub(super) fn spill_over<'a>(
    graph: &mut Graph<'a>,
    options: &Options,
    seen: &Visited,
    uses_keys: bool,
    memory_limit: Option<usize>,
    retained: memory::FrontierBytes,
    estimate: impl FnOnce(&Graph<'a>) -> usize,
) -> Result<bool, String> {
    spill_over_with_signal(
        graph,
        options,
        seen,
        uses_keys,
        memory_limit,
        retained,
        false,
        estimate,
    )
}

#[inline(always)]
pub(super) fn spill_over_with_signal<'a>(
    graph: &mut Graph<'a>,
    options: &Options,
    seen: &Visited,
    uses_keys: bool,
    memory_limit: Option<usize>,
    retained: memory::FrontierBytes,
    spill_requested: bool,
    estimate: impl FnOnce(&Graph<'a>) -> usize,
) -> Result<bool, String> {
    if seen.diag {
        memory::print_memory_diag(graph, seen, retained, memory_limit);
    }
    if graph.spill.is_none()
        && memory_limit.is_some_and(|limit| {
            spill_requested
                || estimate(graph) > limit
                || match crate::memory::test_spill_states() {
                    Some(states) => graph.states.len() >= states,
                    None => crate::memory::near_limit(),
                }
        })
    {
        memory::print_memory_event(graph, seen, retained, memory_limit);
        spill_state_tables(graph, options, seen, uses_keys)?;
        return Ok(true);
    }
    Ok(false)
}

#[derive(Clone, Copy, Default)]
pub(super) struct Moved {
    pub(super) seen_set: Option<bool>,
    pub(super) levels: Option<bool>,
}

pub(super) fn note_memory_stop<'a>(
    graph: &Graph<'a>,
    seen: &Visited,
    moved: Moved,
    frontier: impl FnOnce(&Graph<'a>) -> memory::FrontierBytes,
) {
    let Some(resident) = crate::memory::stopped_resident_bytes() else {
        return;
    };
    let frontier = frontier(graph);
    memory::observation::event(graph, seen, frontier, None, "limit_stop");
    trace::add_memory_stop_note(|| memory_stop_note(graph, seen, moved, frontier, Some(resident)));
}

pub(super) fn configured_memory_stop(
    graph: &Graph<'_>,
    seen: &Visited,
    moved: Moved,
    frontier: memory::FrontierBytes,
    current: usize,
    extra: usize,
    limit: usize,
) -> String {
    let mb = limit >> 20;
    let note = memory_stop_note(graph, seen, moved, frontier, None);
    format!(
        "the run stopped at its memory limit: the seen sweep temporary reservation of \
         {current} + {extra} bytes is over the limit of {mb} MB; raise --memory-limit{note}"
    )
}

fn moved_text(graph: &Graph<'_>, moved: Moved, on_disk: bool) -> String {
    let parts = [
        ("the state table", Some(on_disk)),
        ("the parent links", Some(graph.parents.on_disk())),
        ("the levels waiting to expand", moved.levels),
        ("the seen set", moved.seen_set),
    ];
    let names = |wanted: bool| {
        parts
            .iter()
            .filter(|(_, at)| *at == Some(wanted))
            .map(|(name, _)| *name)
            .collect::<Vec<_>>()
            .join(", ")
    };
    let (disk, memory) = (names(true), names(false));
    let mut text = if disk.is_empty() {
        "nothing had moved to disk: no decision to spill came before the limit".to_string()
    } else if memory.is_empty() {
        format!("on disk: {disk}")
    } else {
        format!("on disk: {disk}; in memory: {memory}")
    };
    let entry_ids = memory::seen_entry_ids();
    if entry_ids > 0 {
        text.push_str(&format!(
            "; the move of the seen set to disk held {} MB of state IDs",
            (entry_ids + (1 << 19)) >> 20
        ));
    }
    text
}

fn memory_stop_note(
    graph: &Graph<'_>,
    seen: &Visited,
    moved: Moved,
    frontier: memory::FrontierBytes,
    resident: Option<u64>,
) -> String {
    let on_disk = !graph.states.is_resident();
    let tables = graph.states.memory_capacity_bytes() + graph.keys.memory_capacity_bytes();
    let frontier_shared = graph.counted_twice(frontier) - graph.shared_bytes;
    let visited = seen.estimated_bytes();
    let visited_own = visited.saturating_sub(graph.shared_bytes);
    let rows =
        (graph.state_bytes + tables + (visited - visited_own)).saturating_sub(graph.shared_bytes);
    let links = graph.parents.memory_bytes()
        + graph.labels.capacity() * std::mem::size_of::<TransitionLabel<'_>>()
        + (graph.constraint_stopped.capacity() + graph.action_stopped.capacity())
            * (std::mem::size_of::<usize>() + 1);
    let parts = [
        ("state table", if on_disk { 0 } else { rows }),
        ("visited set", visited_own),
        ("frontier", frontier.total.saturating_sub(frontier_shared)),
        (
            "graph edges",
            graph.edges.capacity() * std::mem::size_of::<GraphEdge<'_>>()
                + graph.edge_heap_bytes
                + graph.adjacency.capacity() * std::mem::size_of::<Vec<u32>>(),
        ),
        ("values", graph.arena.allocated_bytes()),
        ("state rows in slabs", row_slab::mapped_slab_bytes()),
        (
            if on_disk {
                "parent links and disk offsets"
            } else {
                "parent links"
            },
            links + if on_disk { tables } else { 0 },
        ),
    ];
    let mb = |bytes: u64| (bytes + (1 << 19)) >> 20;
    let held: usize = parts.iter().map(|(_, bytes)| bytes).sum();
    let listed = parts
        .iter()
        .filter(|(_, bytes)| mb(*bytes as u64) > 0)
        .map(|(name, bytes)| format!("{name} {} MB", mb(*bytes as u64)))
        .collect::<Vec<_>>()
        .join(", ");
    let table = moved_text(graph, moved, on_disk);
    let other = match resident.map_or(0, |bytes| mb(bytes.saturating_sub(held as u64))) {
        0 => String::new(),
        other => format!(
            "; the other {other} MB of the resident memory are not in the estimate: the program, \
             the caches of the workers, the work of the level in progress and memory that the \
             allocator keeps"
        ),
    };
    format!(
        ". At the stop the search held {} states; {table}. Estimated payload in memory: \
         {listed}{other}",
        graph.states.len()
    )
}

#[inline(always)]
pub(super) fn next_frontier<T>(graph: &Graph<'_>, stopped: bool, next: Vec<T>) -> Option<Vec<T>> {
    if graph.incomplete || graph.timed_out || graph.interrupted || graph.error.is_some() || stopped
    {
        None
    } else {
        Some(next)
    }
}

#[cfg(test)]
#[path = "search_lifecycle_tests.rs"]
mod tests;
