use super::super::cut_parts::Cut;
use super::super::stop_trace::{self, ErrorKind};
use super::*;
use std::sync::atomic::AtomicUsize;

struct Outcome {
    id: usize,
    index: usize,
    failed: Result<Vec<String>, RuntimeError>,
    checked: Option<Result<checks::Checked, RuntimeError>>,
}

pub(super) fn check(
    search: &Search<'_, '_>,
    frontier: &[(usize, EncodedState)],
    parallel: bool,
) -> HashSet<usize> {
    let first = AtomicUsize::new(usize::MAX);
    let outcomes = if parallel {
        chunks(search, frontier, &first)
    } else {
        vec![check_range(search, frontier, 0, &first)]
    };
    let end = first.load(Ordering::Relaxed);
    let traced = search.trace_level_start((end != usize::MAX).then_some((end as u32, 0)));
    let mut stopped = HashSet::default();
    let mut error = None;
    for outcome in outcomes.into_iter().flatten() {
        if outcome.index > end {
            break;
        }
        let failed = match outcome.failed {
            Ok(failed) => failed,
            Err(failure) => {
                error = Some((outcome.index, failure));
                break;
            }
        };
        if !failed.is_empty() {
            stopped.insert(outcome.id);
            let mut shared = search.shared.lock_any();
            let new = shared.graph.constraint_stopped.insert(outcome.id);
            for name in failed.into_iter().filter(|_| new) {
                *shared
                    .graph
                    .constraint_counts
                    .get_mut(&name)
                    .expect("reported constraint belongs to spec") += 1;
            }
        }
        match outcome.checked {
            Some(Err(failure)) => {
                error = Some((outcome.index, failure));
                break;
            }
            Some(checked) => search.record_checks(outcome.id, checked),
            None => {}
        }
        if search.stopped.load(Ordering::Relaxed) {
            break;
        }
    }
    if let Some((index, failure)) = error {
        search.fail_kind(failure, ErrorKind::Initial, Some((index as u32, 0)));
        let cut = Cut {
            source: index,
            t: 0,
            through: false,
        };
        let by = stop_trace::cut_by(false, false, Some(cut), cut);
        search.trace_level_end(traced, &search.shared.lock_any(), 0, 0, Some((cut, by)));
    }
    stopped
}

#[cfg(feature = "native")]
fn chunks(
    search: &Search<'_, '_>,
    frontier: &[(usize, EncodedState)],
    first: &AtomicUsize,
) -> Vec<Vec<Outcome>> {
    let size = frontier.len().div_ceil(search.options.workers);
    thread::scope(|scope| {
        let check_chunk = |offset: usize, chunk| {
            search
                .explorer
                .with_worker_caches(|| check_range(search, chunk, offset, first))
        };
        let handles: Vec<_> = frontier
            .chunks(size)
            .enumerate()
            .map(|(at, chunk)| {
                let handle = trace::spawn_native(scope, "talia-native-init", move || {
                    check_chunk(at * size, chunk)
                });
                (at * size, chunk, handle)
            })
            .collect();
        handles
            .into_iter()
            .map(|(offset, chunk, handle)| match handle {
                Some(handle) => handle.join().expect("native initial-state worker finished"),
                None => check_chunk(offset, chunk),
            })
            .collect()
    })
}

#[cfg(not(feature = "native"))]
fn chunks(
    search: &Search<'_, '_>,
    frontier: &[(usize, EncodedState)],
    first: &AtomicUsize,
) -> Vec<Vec<Outcome>> {
    vec![check_range(search, frontier, 0, first)]
}

fn check_range(
    search: &Search<'_, '_>,
    frontier: &[(usize, EncodedState)],
    offset: usize,
    first: &AtomicUsize,
) -> Vec<Outcome> {
    if offset == 0 {
        hold_first_chunk(first);
    }
    let mut outcomes = Vec::new();
    for (at, (id, encoded)) in frontier.iter().enumerate() {
        let index = offset + at;
        if index > first.load(Ordering::Relaxed) || search.should_stop() {
            break;
        }
        let state = encoded.decode_in(search.explorer);
        let failed = search
            .explorer
            .scenario_environment(search.scenario)
            .and_then(|mut environment| {
                search
                    .explorer
                    .failed_constraints(search.spec, &state, &mut environment)
            });
        let checked = failed.is_ok().then(|| checks::state(search, &state));
        let failure = failed.is_err() || matches!(checked, Some(Err(_)));
        outcomes.push(Outcome {
            id: *id,
            index,
            failed,
            checked,
        });
        if failure {
            first.fetch_min(index, Ordering::Relaxed);
            break;
        }
    }
    outcomes
}

fn hold_first_chunk(first: &AtomicUsize) {
    static HOLD: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if !*HOLD.get_or_init(|| crate::test_hook!("HOLD_INIT_CHUNK").is_ok()) {
        return;
    }
    let started = Instant::now();
    let released_by = loop {
        if first.load(Ordering::Relaxed) != usize::MAX {
            break "place";
        }
        if started.elapsed() >= std::time::Duration::from_secs(5) {
            break "time";
        }
        std::thread::sleep(std::time::Duration::from_millis(1));
    };
    crate::observe::engine_event(
        "test_hold",
        || serde_json::json!({ "chunk": 0, "released_by": released_by }),
    );
}
