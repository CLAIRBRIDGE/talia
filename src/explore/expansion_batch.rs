use super::*;

fn effective_workers(pool: &WorkerPool<'_>, workers: usize, sources: usize) -> usize {
    #[cfg(not(feature = "native"))]
    let _ = pool;
    #[cfg(feature = "native")]
    let workers = if workers > 1 {
        workers.min(pool.workers.len())
    } else {
        workers
    };
    workers.max(1).min(sources.max(1))
}

pub(in crate::explore) fn batch_size(
    pool: &WorkerPool<'_>,
    workers: usize,
    sources: usize,
) -> usize {
    static SOURCES: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    SOURCES
        .get_or_init(|| {
            crate::test_hook!("EXPANSION_BATCH_SOURCES")
                .ok()
                .and_then(|value| value.parse::<usize>().ok())
                .filter(|size| *size > 0)
        })
        .unwrap_or_else(|| effective_workers(pool, workers, sources).saturating_mul(256))
}

fn push_serial_expansion<'a>(
    results: &mut Vec<Expansion<'a>>,
    hit_deadline: &mut bool,
    expansion: Expansion<'a>,
) -> bool {
    *hit_deadline |= expansion.timed_out;
    let stop = expansion.successors.is_err() || *hit_deadline;
    results.push(expansion);
    stop
}

pub(in crate::explore) fn expand_batch_with_pool<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    frontier: &Arc<Vec<(usize, EncodedState)>>,
    range: std::ops::Range<usize>,
    spec: &str,
    action_stopped: &HashSet<usize>,
    workers: usize,
    deadline: Option<Instant>,
    transient_limit: Option<usize>,
    pool: &mut WorkerPool<'a>,
    seen: &Visited,
    symmetry: Option<&SymmetryGroup>,
) -> ExpandedLevel<'a> {
    #[cfg(not(feature = "native"))]
    let _ = &pool;
    let workers = effective_workers(pool, workers, frontier.len());
    let batch = &frontier[range.clone()];
    let (mut expansions, batch_counts, hit_deadline) = if cfg!(not(feature = "native"))
        || workers == 1
    {
        explorer.with_worker_caches(|| {
                let mut counts = SiteCounts::new(explorer);
                let mut expansions = Vec::with_capacity(batch.len());
                let mut hit_deadline = false;
                #[cfg_attr(
                    not(feature = "spec-trace"),
                    expect(
                        clippy::unused_enumerate_index,
                        reason = "The fetch marker needs the batch position only when spec tracing is enabled"
                    )
                )]
                for (_position, (id, state)) in batch.iter().enumerate() {
                    spec_state!(fingerprint(state.as_bytes()).0, state.as_bytes());
                    spec_step!(
                        "worker_search_run_fetch",
                        index = range.start + _position,
                        source = fingerprint(state.as_bytes()).0,
                        id = *id,
                    );
                    let Some(expansion) = expand_state(
                        explorer,
                        scenario,
                        *id,
                        state,
                        spec,
                        action_stopped.contains(id),
                        &mut counts,
                        deadline,
                        seen,
                        symmetry,
                    ) else {
                        hit_deadline = true;
                        break;
                    };
                    if push_serial_expansion(&mut expansions, &mut hit_deadline, expansion) {
                        break;
                    }
                }
                spec_step!(
                    "worker_search_run_fetch",
                    index = range.start + batch.len(),
                    source = -1i64,
                );
                (expansions, counts, hit_deadline)
            })
    } else {
        #[cfg(feature = "native")]
        {
            let chunk = batch.len().div_ceil(workers);
            let dynamic = !explorer.no_dynamic_expansion;
            let next = dynamic.then(|| Arc::new(std::sync::atomic::AtomicUsize::new(0)));
            let stopped: Option<Arc<Vec<bool>>> = dynamic.then(|| {
                Arc::new(
                    batch
                        .iter()
                        .map(|(id, _)| action_stopped.contains(id))
                        .collect(),
                )
            });
            let batch_start = range.start;
            let mut active = 0;
            for (worker, ids) in batch.chunks(chunk).enumerate() {
                let start = batch_start + worker * chunk;
                let range = if dynamic {
                    batch_start..batch_start + batch.len()
                } else {
                    start..start + ids.len()
                };
                let stopped = stopped.as_ref().map(Arc::clone).unwrap_or_else(|| {
                    Arc::new(
                        ids.iter()
                            .map(|(id, _)| action_stopped.contains(id))
                            .collect(),
                    )
                });
                pool.workers[worker]
                    .0
                    .send(ExpansionWork {
                        frontier: Arc::clone(frontier),
                        range,
                        stopped,
                        next: next.as_ref().map(Arc::clone),
                        deadline,
                    })
                    .expect("native exploration worker panicked");
                active += 1;
            }
            let mut indexed = Vec::with_capacity(batch.len());
            let mut counts = SiteCounts::new(explorer);
            for (_, output) in &pool.workers[..active] {
                let (worker_expansions, worker_counts) =
                    output.recv().expect("native exploration worker panicked");
                indexed.extend(worker_expansions);
                counts.merge(worker_counts);
            }
            if dynamic {
                indexed.sort_unstable_by_key(|(position, _)| *position);
            }
            let expansions: Vec<Expansion<'a>> = indexed
                .into_iter()
                .map(|(_, expansion)| expansion)
                .collect();
            let hit_deadline = expansions.len() != range.len()
                || expansions.iter().any(|expansion| expansion.timed_out);
            (expansions, counts, hit_deadline)
        }
        #[cfg(not(feature = "native"))]
        unreachable!("non-native expansion is sequential")
    };
    expansions.sort_by_key(|result| result.id);
    let transient_bytes = expansions
        .iter()
        .map(Expansion::estimated_bytes)
        .sum::<usize>();
    let memory_exceeded = transient_limit.is_some_and(|limit| transient_bytes > limit);
    ExpandedLevel {
        timed_out: !memory_exceeded && hit_deadline,
        expansions,
        site_counts: batch_counts,
        memory_exceeded,
    }
}

#[test]
fn serial_expansion_keeps_both_the_runtime_error_and_the_deadline() {
    for timed_out in [false, true] {
        let error = RuntimeError {
            stop: None,
            message: "division requires a positive divisor".into(),
            source: Span {
                file: "batch.tal".into(),
                line: 3,
                column: 2,
                start: 0,
                end: 0,
                node: None,
            },
        };
        let expansion = Expansion {
            id: 0,
            successors: Err(error),
            timed_out,
            failed_constraints: vec![],
            sites: vec![],
        };
        let mut results = Vec::new();
        let mut hit_deadline = false;
        assert!(push_serial_expansion(
            &mut results,
            &mut hit_deadline,
            expansion
        ));
        assert_eq!(hit_deadline, timed_out);
        assert_eq!(results.len(), 1);
        assert!(
            results[0]
                .successors
                .as_ref()
                .is_err_and(|err| err.stop.is_none())
        );
    }
}
