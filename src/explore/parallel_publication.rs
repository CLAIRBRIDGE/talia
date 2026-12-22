use super::*;
#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
use crate::spec_trace::spec_step;

pub(super) struct Edge<'a> {
    pub changed_variables: Vec<bool>,
    pub fairness_instances: Vec<ActionInstance<'a>>,
}

pub(super) type Prepared<'a> = Option<Result<Edge<'a>, RuntimeError>>;

pub(super) fn prepare<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    candidates: &mut Vec<(usize, successor::Successor<'a>)>,
    frontier: &HashMap<usize, &EncodedState>,
    shared_frontier: &Arc<Vec<(usize, EncodedState)>>,
    conditions: &[liveness::FairCondition<'a>],
    options: &Options,
    memory_limit: Option<usize>,
    deadline: Option<Instant>,
    started: Instant,
    limit: Option<ExploreLimit<'_>>,
    pool: Option<&mut ordered_search::publication_pool::Pool<'a>>,
) -> Option<Vec<Prepared<'a>>> {
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    {
        crate::observe::engine_event("publication_batch", || {
            serde_json::json!({
                "candidates": candidates.len(),
                "conditions": conditions.len(),
            })
        });
        if options.workers < 2
            || options.disabled_optimizations.parallel_publish
            || options.deterministic
            || options.graph
            || options.stop_at_first
            || conditions.is_empty()
            || candidates.is_empty()
            || candidates.len() < threshold(options, pool.is_some())
        {
            return None;
        }
        let variables = candidates[0].1.transition.successor.0.len();
        let per_edge = std::mem::size_of::<Prepared<'_>>()
            + variables
            + conditions
                .iter()
                .map(liveness::FairCondition::staging_bytes)
                .sum::<usize>();
        if memory_limit.is_some_and(|limit| candidates.len().saturating_mul(per_edge) > limit / 16)
        {
            return None;
        }
        let workers = options.workers.min(candidates.len());
        crate::observe::engine_event("publication_prepare", || {
            serde_json::json!({
                "candidates": candidates.len(),
                "workers": workers,
            })
        });
        if let Some(pool) = pool {
            return pool.prepare(candidates, shared_frontier);
        }
        prepare_borrowed(
            explorer,
            scenario,
            candidates,
            frontier,
            conditions,
            options,
            memory_limit,
            deadline,
            started,
            limit,
        )
    }
    #[cfg(not(all(feature = "native", not(target_arch = "wasm32"))))]
    {
        let _ = (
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
        );
        None
    }
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
pub(super) fn prepare_borrowed<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    candidates: &[(usize, successor::Successor<'a>)],
    frontier: &HashMap<usize, &EncodedState>,
    conditions: &[liveness::FairCondition<'a>],
    options: &Options,
    memory_limit: Option<usize>,
    deadline: Option<Instant>,
    started: Instant,
    limit: Option<ExploreLimit<'_>>,
) -> Option<Vec<Prepared<'a>>> {
    if candidates.is_empty() {
        return Some(Vec::new());
    }
    let workers = options.workers.min(candidates.len()).max(1);
    let chunk_size = candidates.len().div_ceil(workers);
    let stop = || search_lifecycle::stop_due(options, started, deadline, limit);
    thread::scope(|scope| {
        let mut tasks = Vec::new();
        for chunk in candidates.chunks(chunk_size) {
            let stop = &stop;
            tasks.push(trace::spawn_native(
                scope,
                "talia-native-publication",
                move || {
                    let _encoding_scope = diagnostics::Scope::enter(explorer);
                    explorer.with_worker_caches(|| {
                        let mut decoded = HashMap::default();
                        let mut cache =
                            fairness_cache::Successors::for_worker(memory_limit, workers);
                        chunk
                            .iter()
                            .map(|(id, successor)| {
                                if stop() || successor.transition.assertion.is_some() {
                                    return None;
                                }
                                spec_step!(
                                    "parallel_publication_edge",
                                    target = fingerprint(successor.encoded.as_bytes()).0,
                                );
                                let before = predecessor(explorer, &mut decoded, *id, frontier[id]);
                                Some(edge(
                                    explorer,
                                    scenario,
                                    before,
                                    &successor.transition.successor,
                                    &successor.transition.instances,
                                    conditions,
                                    *id,
                                    &successor.encoded,
                                    &mut cache,
                                ))
                            })
                            .collect::<Vec<_>>()
                    })
                },
            )?);
        }
        Some(
            tasks
                .into_iter()
                .flat_map(|task| task.join().expect("native publication worker panicked"))
                .collect(),
        )
    })
}

pub(super) fn deterministic_turned_it_off(
    options: &Options,
    prepared: &search_setup::Prepared<'_>,
) -> bool {
    options.deterministic
        && enabled(
            &Options {
                deterministic: false,
                ..options.clone()
            },
            prepared,
        )
}

pub(super) fn enabled(options: &Options, prepared: &search_setup::Prepared<'_>) -> bool {
    cfg!(all(feature = "native", not(target_arch = "wasm32")))
        && options.workers > 1
        && !options.disabled_optimizations.parallel_publish
        && !options.deterministic
        && !options.graph
        && !options.stop_at_first
        && prepared.needs_liveness
        && !prepared.fairness_conditions.is_empty()
}

#[inline(always)]
pub(super) fn edge<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    before: &State<'a>,
    after: &State<'a>,
    instances: &[ActionInstance<'a>],
    conditions: &[liveness::FairCondition<'a>],
    id: usize,
    encoded: &EncodedState,
    cache: &mut fairness_cache::Successors,
) -> Result<Edge<'a>, RuntimeError> {
    let changed_variables = before
        .0
        .iter()
        .zip(&after.0)
        .map(|(before, after)| before != after)
        .collect();
    liveness::matching_fairness_instances(
        explorer, scenario, before, after, instances, conditions, id, encoded, cache,
    )
    .map(|fairness_instances| Edge {
        changed_variables,
        fairness_instances,
    })
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
fn threshold(options: &Options, batched: bool) -> usize {
    static TEST: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    TEST.get_or_init(|| {
        crate::test_hook!("PUBLICATION_EDGE_THRESHOLD")
            .ok()
            .and_then(|value| value.parse::<usize>().ok())
            .filter(|threshold| *threshold > 0)
    })
    .unwrap_or_else(|| {
        let whole = crate::spec_trace::spec_edge_threshold!();
        if batched {
            whole.min(options.workers.saturating_mul(256))
        } else {
            whole
        }
    })
}
