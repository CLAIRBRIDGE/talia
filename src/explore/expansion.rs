use super::*;
use crate::spec_trace::{spec_state, spec_step};

#[path = "expansion_batch.rs"]
mod batch;
pub(super) use batch::{batch_size, expand_batch_with_pool};

impl<'a> Expansion<'a> {
    pub(super) fn estimated_bytes(&self) -> usize {
        std::mem::size_of::<Self>().saturating_add(self.successors.as_ref().map_or(
            0,
            |successors| {
                successors
                    .iter()
                    .map(|successor| successor.transition.estimated_bytes(&successor.encoded))
                    .sum()
            },
        ))
    }
}

thread_local! {
    static OWN_SITES: std::cell::RefCell<Option<SiteCounts>> = const { std::cell::RefCell::new(None) };
}

#[allow(clippy::too_many_arguments)]
pub(super) fn expand_state<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    id: usize,
    state: &EncodedState,
    spec: &str,
    action_stopped: bool,
    site_counts: &mut SiteCounts,
    deadline: Option<Instant>,
    seen: &Visited,
    symmetry: Option<&SymmetryGroup>,
) -> Option<Expansion<'a>> {
    if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
        return None;
    }
    let failed = |error: RuntimeError| Expansion {
        id,
        successors: Err(error),
        timed_out: false,
        failed_constraints: vec![],
        sites: vec![],
    };
    let encoded = state;
    let state = state.decode_in(explorer);
    let mut environment = match explorer.scenario_environment(scenario) {
        Ok(environment) => environment,
        Err(error) => return Some(failed(error)),
    };
    let failed_constraints = match explorer
        .cached_constraints(scenario, spec, encoded)
        .map(Ok)
        .unwrap_or_else(|| explorer.failed_constraints(spec, &state, &mut environment))
    {
        Ok(failed_constraints) => failed_constraints,
        Err(error) => return Some(failed(error)),
    };
    let (successors, sites) = OWN_SITES.with(|own| {
        let mut own = own.borrow_mut();
        let own = match own.as_mut() {
            Some(own)
                if own.chooses.len() == site_counts.chooses.len()
                    && own.actions.len() == site_counts.actions.len() =>
            {
                own
            }
            _ => own.insert(SiteCounts::new(explorer)),
        };
        let successors = if failed_constraints.is_empty() && !action_stopped {
            explorer
                .counted_successors(scenario, &state, own)
                .and_then(|successors| {
                    let stop = || {
                        trace::interrupted() || deadline.is_some_and(|end| Instant::now() >= end)
                    };
                    successors
                        .into_iter()
                        .take_while(|_| !stop())
                        .filter_map(|transition| {
                            if let Err(error) = explorer.poll_work() {
                                return Some(Err(error));
                            }
                            explorer
                                .action_constraint_allows(
                                    spec,
                                    &state,
                                    &transition.successor,
                                    &mut environment,
                                )
                                .and_then(|allowed| {
                                    successor::prepare_until(
                                        explorer, scenario, spec, transition, !allowed, seen,
                                        symmetry, &stop,
                                    )
                                })
                                .transpose()
                        })
                        .collect()
                })
        } else {
            Ok(vec![])
        };
        (successors, own.take_rows(site_counts))
    });
    spec_step!("worker_search_expand", exit = true, target = -1i64);
    Some(Expansion {
        id,
        successors,
        timed_out: deadline.is_some_and(|deadline| Instant::now() >= deadline),
        failed_constraints,
        sites,
    })
}

pub(super) struct WorkerPool<'a> {
    arena_lifetime: std::marker::PhantomData<&'a ValueArena>,
    #[cfg(feature = "native")]
    workers: Vec<(
        std::sync::mpsc::Sender<ExpansionWork>,
        std::sync::mpsc::Receiver<(Vec<(usize, Expansion<'a>)>, SiteCounts)>,
    )>,
}

#[cfg(feature = "native")]
struct ExpansionWork {
    frontier: Arc<Vec<(usize, EncodedState)>>,
    range: std::ops::Range<usize>,
    stopped: Arc<Vec<bool>>,
    next: Option<Arc<std::sync::atomic::AtomicUsize>>,
    deadline: Option<Instant>,
}

pub(super) fn with_worker_pool<'a, R>(
    explorer: &Explorer<'a>,
    scenario: &str,
    spec: &str,
    workers: usize,
    seen: &Visited,
    symmetry: Option<&SymmetryGroup>,
    run: impl FnOnce(&mut WorkerPool<'a>) -> R,
) -> R {
    #[cfg(feature = "native")]
    {
        thread::scope(|scope| {
            let mut pool = WorkerPool {
                arena_lifetime: std::marker::PhantomData,
                workers: Vec::new(),
            };
            if workers > 1 {
                for _ in 0..workers {
                    let (sender, receiver) = std::sync::mpsc::channel::<ExpansionWork>();
                    let (results, output) = std::sync::mpsc::channel();
                    #[cfg(feature = "spec-trace")]
                    let spec_worker = pool.workers.len();
                    let started = trace::spawn_native(scope, "talia-native-worker", move || {
                        crate::spec_trace::spec_thread!(spec_worker);
                        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
                        let _encoding_scope = diagnostics::Scope::enter(explorer);
                        while let Ok(work) = receiver.recv() {
                            let (expansions, counts) = explorer.with_worker_caches(|| {
                                let mut counts = SiteCounts::new(explorer);
                                let mut expansions = Vec::new();
                                let mut visit = |position: usize, stopped| {
                                    let (id, state) = &work.frontier[position];
                                    let expansion = expand_state(
                                        explorer,
                                        scenario,
                                        *id,
                                        state,
                                        spec,
                                        stopped,
                                        &mut counts,
                                        work.deadline,
                                        seen,
                                        symmetry,
                                    );
                                    if let Some(expansion) = expansion {
                                        expansions.push((position, expansion));
                                    }
                                };
                                if let Some(next) = &work.next {
                                    loop {
                                        #[cfg(feature = "spec-trace")]
                                        let mut atomic = Some(crate::spec_trace::atomic_section());
                                        let offset = next
                                            .fetch_add(16, std::sync::atomic::Ordering::Relaxed);
                                        if offset >= work.range.len() {
                                            spec_step!(
                                                "worker_search_run_fetch",
                                                index = offset,
                                                source = -1i64,
                                            );
                                            break;
                                        }
                                        for local in offset..(offset + 16).min(work.range.len()) {
                                            spec_state!(
                                                fingerprint(
                                                    work.frontier[work.range.start + local]
                                                        .1
                                                        .as_bytes()
                                                )
                                                .0,
                                                work.frontier[work.range.start + local]
                                                    .1
                                                    .as_bytes()
                                            );
                                            spec_step!(
                                                "worker_search_run_fetch",
                                                index = work.range.start + local,
                                                source = fingerprint(
                                                    work.frontier[work.range.start + local]
                                                        .1
                                                        .as_bytes()
                                                )
                                                .0,
                                                id = work.frontier[work.range.start + local].0,
                                            );
                                            #[cfg(feature = "spec-trace")]
                                            drop(atomic.take());
                                            visit(work.range.start + local, work.stopped[local]);
                                        }
                                    }
                                } else {
                                    for (local, stopped) in work.stopped.iter().copied().enumerate()
                                    {
                                        visit(work.range.start + local, stopped);
                                    }
                                }
                                (expansions, counts)
                            });
                            drop(work);
                            if results.send((expansions, counts)).is_err() {
                                break;
                            }
                        }
                    });
                    if started.is_none() {
                        break;
                    }
                    pool.workers.push((sender, output));
                }
            }
            run(&mut pool)
        })
    }
    #[cfg(not(feature = "native"))]
    {
        let _ = (explorer, scenario, spec, workers, seen, symmetry);
        run(&mut WorkerPool {
            arena_lifetime: std::marker::PhantomData,
        })
    }
}

#[cfg(test)]
pub(super) fn expand_level<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    frontier: &[(usize, EncodedState)],
    spec: &str,
    action_stopped: &HashSet<usize>,
    workers: usize,
    deadline: Option<Instant>,
    transient_limit: Option<usize>,
) -> ExpandedLevel<'a> {
    let seen = Visited::new(workers, true);
    with_worker_pool(explorer, scenario, spec, workers, &seen, None, |pool| {
        expand_level_with_pool(
            explorer,
            scenario,
            &Arc::new(frontier.to_vec()),
            spec,
            action_stopped,
            workers,
            deadline,
            transient_limit,
            pool,
            &seen,
            None,
        )
    })
}

pub(super) fn expand_level_with_pool<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    frontier: &Arc<Vec<(usize, EncodedState)>>,
    spec: &str,
    action_stopped: &HashSet<usize>,
    workers: usize,
    deadline: Option<Instant>,
    transient_limit: Option<usize>,
    pool: &mut WorkerPool<'a>,
    seen: &Visited,
    symmetry: Option<&SymmetryGroup>,
) -> ExpandedLevel<'a> {
    let size = batch_size(pool, workers, frontier.len());
    let mut output = Vec::with_capacity(frontier.len());
    let mut site_counts = SiteCounts::new(explorer);
    let mut transient_bytes = 0usize;
    let mut memory_exceeded = false;
    let mut timed_out = false;
    for start in (0..frontier.len()).step_by(size) {
        let batch = expand_batch_with_pool(
            explorer,
            scenario,
            frontier,
            start..start.saturating_add(size).min(frontier.len()),
            spec,
            action_stopped,
            workers,
            deadline,
            None,
            pool,
            seen,
            symmetry,
        );
        let failed = batch
            .expansions
            .iter()
            .any(|expansion| expansion.successors.is_err());
        timed_out |= batch.timed_out;
        transient_bytes = transient_bytes.saturating_add(
            batch
                .expansions
                .iter()
                .map(Expansion::estimated_bytes)
                .sum::<usize>(),
        );
        output.extend(batch.expansions);
        site_counts.merge(batch.site_counts);
        if transient_limit.is_some_and(|limit| transient_bytes > limit) {
            memory_exceeded = true;
            break;
        }
        if failed || timed_out {
            break;
        }
    }
    ExpandedLevel {
        timed_out: !memory_exceeded && timed_out,
        expansions: output,
        site_counts,
        memory_exceeded,
    }
}

#[cfg(test)]
#[test]
fn single_worker_expansion_stops_after_an_error_without_timing_out() {
    let source = "state lane: 0..3\ninit { choose l in 0..1 { lane = l } }\naction boom { require lane == 0 && (1 // 0 > 0)\n  next { lane' = 2 } }\naction later { require lane == 1\n  next { lane' = 3 } }\nstep { choose { boom\n  later } }\nspec main { allow Deadlock }";
    let checked = crate::check::check(crate::parser::parse("exp.tal", source).unwrap()).unwrap();
    let compiled = crate::backend::compile(&checked, "Exp").unwrap();
    let options = Options::default();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compiled.source, &checked, &arena);
    let started = Instant::now();
    let prepared = search_setup::prepare(
        &explorer,
        "main",
        &compiled.artifacts.jobs,
        None,
        &options,
        started,
        None,
    )
    .unwrap_or_else(|_| panic!("initial state"));
    assert_eq!(prepared.initial_frontier.len(), 2);
    let level = expand_level(
        &explorer,
        "main",
        &prepared.initial_frontier,
        "main",
        &HashSet::default(),
        1,
        Some(started + Duration::from_secs(10)),
        None,
    );
    assert!(!level.timed_out);
    assert_eq!(level.expansions.len(), 1);
    assert_eq!(level.expansions[0].id, 0);
    assert!(level.expansions[0].successors.is_err());
}
