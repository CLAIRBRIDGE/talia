use super::*;

pub(in super::super) fn print_memory_diag<'a>(
    graph: &Graph<'a>,
    seen: &Visited,
    frontier: FrontierBytes,
    limit: Option<usize>,
) {
    static START: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();
    static NEXT_MS: AtomicU64 = AtomicU64::new(0);
    let now = START.get_or_init(Instant::now).elapsed().as_millis() as u64;
    if now < NEXT_MS.load(Ordering::Relaxed) {
        return;
    }
    let period = crate::test_hook!("MEMORY_PERIOD_MS")
        .ok()
        .and_then(|value| value.parse::<u64>().ok())
        .unwrap_or(1000);
    let gap = if now < PERIODIC_SLOW_AFTER_S * 1000 {
        period
    } else {
        period * 10
    };
    NEXT_MS.store(now + gap, Ordering::Relaxed);
    super::observation::event(graph, seen, frontier, limit, "periodic");
}

const PERIODIC_SLOW_AFTER_S: u64 = 600;

static EVALUATOR_CACHES: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

static SEEN_ENTRY_IDS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

pub(in super::super) fn add_seen_entry_ids(bytes: usize) {
    SEEN_ENTRY_IDS.fetch_add(bytes, Ordering::Relaxed);
}

pub(in super::super) fn sub_seen_entry_ids(bytes: usize) {
    let _ = SEEN_ENTRY_IDS.try_update(Ordering::Relaxed, Ordering::Relaxed, |held| {
        Some(held.saturating_sub(bytes))
    });
}

pub(in super::super) fn seen_entry_ids() -> usize {
    SEEN_ENTRY_IDS.load(Ordering::Relaxed)
}

pub(in super::super) fn set_evaluator_caches(bytes: usize) {
    EVALUATOR_CACHES.store(bytes, Ordering::Relaxed);
}

static EVALUATOR_CACHES_RESIDENT: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

pub(in super::super) fn measure_evaluator_caches(explorer: &Explorer<'_>) -> usize {
    let charge = explorer.parked_worker_caches_bytes();
    set_evaluator_caches(charge);
    static NEXT_WALK_MS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    static START: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();
    let now = START.get_or_init(Instant::now).elapsed().as_millis() as u64;
    if now >= NEXT_WALK_MS.load(Ordering::Relaxed) {
        NEXT_WALK_MS.store(now + 100, Ordering::Relaxed);
        EVALUATOR_CACHES_RESIDENT.store(
            visited::with_resident_charge(|| explorer.parked_worker_caches_bytes()),
            Ordering::Relaxed,
        );
    }
    charge
}

pub(in super::super) fn evaluator_caches_resident() -> usize {
    EVALUATOR_CACHES_RESIDENT.load(Ordering::Relaxed)
}

pub(in super::super) fn evaluator_caches() -> usize {
    EVALUATOR_CACHES.load(Ordering::Relaxed)
}

pub(in super::super) fn print_memory_high(
    graph: &Graph<'_>,
    seen: &Visited,
    frontier: FrontierBytes,
    limit: Option<usize>,
) {
    if seen.diag
        && let Some(high) = crate::memory::take_new_high()
    {
        super::observation::event_named(
            "memory_high",
            graph,
            seen,
            frontier,
            limit,
            "high",
            Some(high),
        );
    }
}

pub(in super::super) fn print_memory_event(
    graph: &Graph<'_>,
    seen: &Visited,
    frontier: FrontierBytes,
    limit: Option<usize>,
) {
    if seen.diag {
        super::observation::event(graph, seen, frontier, limit, "explicit");
    }
}
