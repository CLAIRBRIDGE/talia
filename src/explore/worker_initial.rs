use super::*;
use crate::explore::worker_panic::LockAny;

#[path = "worker_initial_placed.rs"]
mod placed;

pub(super) fn check(search: &Search<'_, '_>, frontier: &[(usize, EncodedState)]) -> HashSet<usize> {
    let started = search.seen.diag.then(Instant::now);
    let parallel = cfg!(feature = "native")
        && search.options.workers > 1
        && frontier.len() >= 1024
        && !search.options.disabled_optimizations.parallel_init
        && !search.discovery();
    let stopped = if search.places_errors() {
        placed::check(search, frontier, parallel)
    } else {
        unplaced(search, frontier, parallel)
    };
    if let Some(started) = started {
        crate::observe::engine_event("initial_checks", || {
            serde_json::json!({
                "scenario": search.scenario,
                "states": frontier.len(),
                "ms": crate::observe::ms(started.elapsed()),
            })
        });
    }
    stopped
}

fn unplaced(
    search: &Search<'_, '_>,
    frontier: &[(usize, EncodedState)],
    parallel: bool,
) -> HashSet<usize> {
    #[cfg(feature = "native")]
    let stopped = if parallel {
        thread::scope(|scope| {
            let chunk_size = frontier.len().div_ceil(search.options.workers);
            let check_chunk = |chunk| {
                search
                    .explorer
                    .with_worker_caches(|| check_range(search, chunk))
            };
            let handles: Vec<_> = frontier
                .chunks(chunk_size)
                .map(|chunk| {
                    let handle =
                        trace::spawn_native(scope, "talia-native-init", move || check_chunk(chunk));
                    (chunk, handle)
                })
                .collect();
            let mut stopped = HashSet::default();
            for (chunk, handle) in handles {
                stopped.extend(match handle {
                    Some(handle) => handle.join().expect("native initial-state worker finished"),
                    None => check_chunk(chunk),
                });
            }
            stopped
        })
    } else {
        check_range(search, frontier)
    };
    #[cfg(not(feature = "native"))]
    let stopped = {
        let _ = parallel;
        check_range(search, frontier)
    };
    stopped
}

fn check_range(search: &Search<'_, '_>, frontier: &[(usize, EncodedState)]) -> HashSet<usize> {
    let mut stopped = HashSet::default();
    for (id, encoded) in frontier {
        if search.should_stop() {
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
        match failed {
            Ok(failed) if !failed.is_empty() => {
                stopped.insert(*id);
                let mut shared = search.shared.lock_any();
                let new = shared.graph.constraint_stopped.insert(*id);
                for name in failed.into_iter().filter(|_| new) {
                    *shared
                        .graph
                        .constraint_counts
                        .get_mut(&name)
                        .expect("reported constraint belongs to spec") += 1;
                }
            }
            Err(error) => {
                search.fail(error);
                break;
            }
            _ => {}
        }
        let checked = checks::state(search, &state);
        search.record_checks(*id, checked);
    }
    stopped
}
