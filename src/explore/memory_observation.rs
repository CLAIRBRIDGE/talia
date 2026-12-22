use super::super::*;
use super::charge::GraphCharge;
use super::split::Split;

impl Split {
    fn fields(self) -> serde_json::Value {
        serde_json::json!({
            "expanded_count": self.expanded_count,
            "expanded_encoding_bytes": self.expanded_encoding_bytes,
            "waiting_count": self.current_count - self.expanded_count,
            "waiting_encoding_bytes": self.current_encoding_bytes - self.expanded_encoding_bytes,
            "active_source_count": self.active_source_count,
            "active_source_encoding_bytes": self.active_source_encoding_bytes,
            "source_map_bytes": self.source_map_bytes,
            "current_count": self.current_count,
            "current_capacity": self.current_capacity,
            "current_encoding_bytes": self.current_encoding_bytes,
            "next_count": self.next_count,
            "next_capacity": self.next_capacity,
            "next_encoding_bytes": self.next_encoding_bytes,
            "publication_pending_bytes": self.publication_pending_bytes,
            "candidate_count": self.candidate_count,
            "candidate_encoding_bytes": self.candidate_encoding_bytes,
            "candidate_accounted_bytes": self.candidate_accounted_bytes,
            "candidate_decoded_capacity": self.candidate_decoded_capacity,
            "candidate_decoded_bytes": self.candidate_decoded_capacity
                * std::mem::size_of::<Value<'_>>(),
            "candidate_argument_bytes": self.candidate_argument_bytes,
            "source_map_capacity": self.source_map_capacity,
            "prepared_count": self.prepared_count,
            "prepared_capacity": self.prepared_capacity,
            "prepared_bytes": self.prepared_bytes,
            "released_count": self.released_count,
            "released_bytes": self.released_bytes,
        })
    }
}

thread_local! {
    static COLLECTION: std::cell::Cell<Option<(usize, usize)>> = const {
        std::cell::Cell::new(None)
    };
}

pub(in crate::explore) fn reset_collection() {
    COLLECTION.with(|sample| sample.set(None));
}

pub(in crate::explore) fn collection(before: usize, after: usize) {
    if crate::observe::engine_log_on() {
        COLLECTION.with(|sample| sample.set(Some((before, after))));
        crate::observe::engine_event(
            "arena_collection",
            || serde_json::json!({ "before": before, "after": after }),
        );
    }
}

#[derive(serde::Serialize)]
struct MemoryEvent<'a> {
    scenario: &'a str,
    sample: &'static str,
    states: usize,
    limit: usize,
    resident: u64,
    estimate: usize,
    #[serde(flatten)]
    charge: GraphCharge,
    ordered_frontier: Option<serde_json::Value>,
    arena_allocated: usize,
    arena_collection_before: Option<usize>,
    arena_collection_after: Option<usize>,
    slabs: usize,
    peak_slabs: usize,
    slab_unmap_failed: usize,
    visited_parts: serde_json::Value,
    recent_scan: Option<[usize; 4]>,
    evaluator_caches: usize,
    seen_entry_ids: usize,
    graph_capture: usize,
    allocator_free: Option<u64>,
    estimate_reserved: usize,
    estimate_resident: usize,
    evaluator_caches_resident: usize,
    program_resident: Option<u64>,
    named_resident: u64,
    unnamed_resident: i64,
    unnamed_resident_pct: f64,
    unnamed_resident_over_5pct: bool,
    estimate_named: u64,
    resident_unnamed: i64,
    resident_unnamed_pct: f64,
    unnamed_over_5pct: bool,
    watch_resident: Option<u64>,
}

pub(in crate::explore) fn event(
    graph: &Graph<'_>,
    seen: &Visited,
    frontier: memory::FrontierBytes,
    limit: Option<usize>,
    sample: &'static str,
) {
    event_named("memory", graph, seen, frontier, limit, sample, None);
}

pub(super) fn event_named(
    name: &'static str,
    graph: &Graph<'_>,
    seen: &Visited,
    frontier: memory::FrontierBytes,
    limit: Option<usize>,
    sample: &'static str,
    watch_resident: Option<u64>,
) {
    crate::observe::engine_event(name, || {
        let collection = COLLECTION.with(std::cell::Cell::get);
        let arena = graph.arena.allocated_bytes();
        let charge = GraphCharge::sample(graph, seen, frontier, arena);
        let resident = crate::memory::read_resident_bytes().unwrap_or(0);
        let estimate = charge.estimate();
        let evaluator_caches = memory::evaluator_caches();
        let allocator_free = crate::memory::trim_watch::free_resident_now();
        let scan = seen.recent_scan();
        let reserved = scan
            .map_or(0, |(_, _, charge, allocated)| {
                charge.saturating_sub(allocated)
            })
            .saturating_add(
                seen.old_table_bytes()
                    .saturating_sub(seen.old_table_allocated_bytes()),
            );
        let estimate_resident = estimate.saturating_sub(reserved);
        let program_resident = crate::memory::read_file_resident_bytes();
        let caches_resident = memory::evaluator_caches_resident().min(evaluator_caches);
        let seen_entry_ids = memory::seen_entry_ids();
        let graph_capture = graph
            .capture
            .as_ref()
            .map_or(0, graph_capture::Capture::bytes);
        let named_resident = (estimate_resident as u64)
            .saturating_add(caches_resident as u64)
            .saturating_add(seen_entry_ids as u64)
            .saturating_add(graph_capture as u64)
            .saturating_add(allocator_free.unwrap_or(0))
            .saturating_add(program_resident.unwrap_or(0));
        LAST_GRAPH_NAMED.store(
            (estimate_resident as u64)
                .saturating_add(caches_resident as u64)
                .saturating_add(graph_capture as u64),
            std::sync::atomic::Ordering::Relaxed,
        );
        LAST_GRAPH_NAMED_STATES.store(
            graph.states.len() as u64,
            std::sync::atomic::Ordering::Relaxed,
        );
        let unnamed_resident = resident as i64 - named_resident as i64;
        let unnamed_resident_pct = if resident > 0 {
            100.0 * unnamed_resident as f64 / resident as f64
        } else {
            0.0
        };
        let named = (estimate as u64)
            .saturating_add(evaluator_caches as u64)
            .saturating_add(seen_entry_ids as u64)
            .saturating_add(graph_capture as u64)
            .saturating_add(allocator_free.unwrap_or(0));
        let unnamed = resident as i64 - named as i64;
        let unnamed_pct = if resident > 0 {
            100.0 * unnamed as f64 / resident as f64
        } else {
            0.0
        };
        serde_json::json!(MemoryEvent {
            scenario: &graph.scenario,
            sample,
            states: graph.states.len(),
            limit: limit.unwrap_or(0),
            resident,
            estimate,
            evaluator_caches,
            seen_entry_ids,
            graph_capture,
            allocator_free,
            estimate_reserved: reserved,
            estimate_resident,
            evaluator_caches_resident: caches_resident,
            program_resident,
            named_resident,
            unnamed_resident,
            unnamed_resident_pct: (unnamed_resident_pct * 100.0).round() / 100.0,
            unnamed_resident_over_5pct: unnamed_resident_pct.abs() > 5.0,
            estimate_named: named,
            resident_unnamed: unnamed,
            recent_scan: scan.map(|(a, b, c, d)| [a, b, c, d]),
            visited_parts: seen
                .estimated_parts()
                .iter()
                .map(|(name, bytes)| ((*name).to_string(), serde_json::json!(bytes)))
                .collect::<serde_json::Map<_, _>>()
                .into(),
            resident_unnamed_pct: (unnamed_pct * 100.0).round() / 100.0,
            unnamed_over_5pct: unnamed_pct.abs() > 5.0,
            watch_resident,
            slabs: charge.slabs(),
            charge,
            ordered_frontier: frontier.ordered.map(Split::fields),
            arena_allocated: arena,
            arena_collection_before: collection.map(|counts| counts.0),
            arena_collection_after: collection.map(|counts| counts.1),
            peak_slabs: row_slab::peak_slabs(),
            slab_unmap_failed: row_slab::unmap_failures(),
        })
    });
}

static LAST_GRAPH_NAMED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static LAST_GRAPH_NAMED_STATES: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

#[cfg(feature = "native")]
pub(in crate::explore) fn stop_fields(resident: u64) -> serde_json::Value {
    use std::sync::atomic::Ordering::Relaxed;
    let graph = LAST_GRAPH_NAMED.load(Relaxed);
    let seen_entry_ids = memory::seen_entry_ids() as u64;
    let allocator_free = crate::memory::trim_watch::free_resident_now();
    let program_resident = crate::memory::read_file_resident_bytes();
    let named_resident = graph
        .saturating_add(seen_entry_ids)
        .saturating_add(allocator_free.unwrap_or(0))
        .saturating_add(program_resident.unwrap_or(0));
    let unnamed_resident = resident as i64 - named_resident as i64;
    let pct = if resident > 0 {
        100.0 * unnamed_resident as f64 / resident as f64
    } else {
        0.0
    };
    serde_json::json!({
        "sample": "hard_stop",
        "resident": resident,
        "graph_named": graph,
        "graph_named_states": LAST_GRAPH_NAMED_STATES.load(Relaxed),
        "seen_entry_ids": seen_entry_ids,
        "allocator_free": allocator_free,
        "program_resident": program_resident,
        "named_resident": named_resident,
        "unnamed_resident": unnamed_resident,
        "unnamed_resident_pct": (pct * 100.0).round() / 100.0,
        "unnamed_resident_over_5pct": pct.abs() > 5.0,
    })
}
