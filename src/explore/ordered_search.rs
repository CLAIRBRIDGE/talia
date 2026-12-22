use super::*;
use crate::spec_trace::spec_step;

#[path = "ordered_checks.rs"]
mod ordered_checks;
#[path = "ordered_disk.rs"]
mod ordered_disk;
#[path = "ordered_level.rs"]
mod ordered_level;
#[path = "ordered_publish.rs"]
mod ordered_publish;
#[path = "ordered_test.rs"]
mod ordered_test;
#[path = "publication_pool.rs"]
pub(super) mod publication_pool;

#[inline(always)]
pub(super) fn run<'a, const PARALLEL: bool, const ALWAYS: bool>(
    explorer: &Explorer<'a>,
    scenario: &str,
    jobs: &[Job],
    symmetry: Option<&SymmetryGroup>,
    limit: Option<ExploreLimit<'_>>,
    options: &Options,
    started: Instant,
    prepared: search_setup::Prepared<'a>,
) -> Graph<'a> {
    let spec = &jobs[0].spec;
    let search_setup::Prepared {
        mut graph,
        initial_frontier,
        seen,
        needs_liveness,
        fairness_conditions,
        property_expressions: properties,
        step_property_expressions,
        uses_keys,
        has_view,
        has_constraints: _,
        worker_path: _,
        at_once: _,
        initial_ids: _,
    } = prepared;
    let safety_properties = if ALWAYS {
        let at = properties
            .iter()
            .position(|(_, kind, _)| kind == "stopped_always")
            .expect("eligible search has auxiliary properties");
        &properties[..at]
    } else {
        &properties[..]
    };
    let mut label_ids = HashMap::default();
    let memory_limit = search_lifecycle::memory_limit(options);
    let mut frontier = Arc::new(initial_frontier);
    let workers = options.workers;
    let diagnostics = PARALLEL && crate::observe::engine_log_on();
    ordered_level::start_run(explorer, options, PARALLEL);
    let step_properties = !step_property_expressions.is_empty();
    if ordered_level::deterministic_turned_it_off(options, step_properties) {
        super::optimize::turned_off_by_deterministic(
            scenario,
            "batch publication",
            super::optimize::BATCH_PUBLICATION_OFF,
        );
    }
    let batch_publication = ordered_level::enabled(options, step_properties);
    let disk_frontier = batch_publication && !options.disabled_optimizations.ordered_frontier_disk;
    let seams = ordered_test::Seams::get();
    let watch = search_lifecycle::Watch {
        options,
        started,
        limit,
    };
    publication_pool::with_pool(
        explorer,
        scenario,
        &fairness_conditions,
        options,
        memory_limit,
        started,
        graph.deadline,
        limit,
        PARALLEL && batch_publication,
        |edge_pool| {
            let run = |pool: &mut expansion::WorkerPool<'a>| {
                let mut probe = view_probe::ViewProbe::new(explorer, spec, has_view, options)
                    .with_properties(&properties);
                let mut expansion_time = Duration::ZERO;
                let mut publication_time = Duration::ZERO;
                let mut checks_evaluated = frontier.len();
                let initial_stop = initial_checks::<ALWAYS>(
                    explorer,
                    scenario,
                    jobs,
                    options,
                    &mut graph,
                    &frontier,
                    &properties,
                    workers,
                    search_lifecycle::state_limit_reached(limit, frontier.len()),
                );
                'levels: while !frontier.is_empty() && !initial_stop {
                    // All workers are idle here and previous-level candidates are gone.
                    // Managed checking retains every surviving graph/cache value root.
                    unsafe {
                        search_lifecycle::collect_level_garbage(
                            explorer,
                            &graph,
                            &fairness_conditions,
                        );
                    }
                    if search_lifecycle::check_stop(&mut graph, options, started, limit, true) {
                        break;
                    }
                    let frontier_bytes = ordered_memory::frontier_bytes(&frontier, &graph.states);
                    match search_lifecycle::maybe_spill(
                        &mut graph,
                        options,
                        &seen,
                        uses_keys,
                        memory_limit,
                        frontier_bytes,
                        explorer.parked_worker_caches_bytes(),
                    ) {
                        Ok(_) => {}
                        Err(error) => {
                            graph.error = Some(engine_error(explorer, error));
                            break;
                        }
                    }
                    let mut resident = !ordered_disk::active(disk_frontier, &graph.states);
                    if !resident {
                        let mut dropped = memory::FrontierBytes::default();
                        ordered_disk::drop_resident(&mut frontier, 0, &mut [], &mut dropped);
                    }
                    let ordered_level::Level {
                        mut retained,
                        mut next_frontier,
                        mut predecessors,
                        mut level_edges,
                        mut fairness_cache,
                        source_end,
                    } = ordered_level::Level::new(
                        &frontier,
                        &graph,
                        memory_limit,
                        needs_liveness || options.graph,
                    );
                    let size = if batch_publication {
                        expansion::batch_size(pool, workers, frontier.len())
                    } else {
                        frontier.len()
                    };
                    let mut stop_now = false;
                    let mut published_batches = 0;
                    for source in (0..frontier.len()).step_by(size) {
                        let batch = source..source.saturating_add(size).min(frontier.len());
                        if !resident
                            && let Err(error) = ordered_disk::load(
                                &mut frontier,
                                batch.clone(),
                                &graph.states,
                                &mut retained,
                            )
                        {
                            graph.error = Some(engine_error(explorer, error));
                            break;
                        }
                        if let Some(split) = &mut retained.ordered {
                            split.begin_batch(&frontier, batch.clone());
                        }
                        let expansion_started = diagnostics.then(Instant::now);
                        let transient_limit =
                            memory_limit.filter(|limit| *limit > 0).map(|limit| {
                                limit.saturating_sub(estimated_graph_bytes(&graph, &seen, retained))
                            });
                        let expanded_level = ordered_level::expand(
                            explorer,
                            scenario,
                            &frontier,
                            batch.clone(),
                            spec,
                            &graph.action_stopped,
                            options,
                            graph.deadline,
                            transient_limit,
                            pool,
                            &seen,
                            symmetry,
                            batch_publication,
                            seams.expansion_events,
                        );
                        spec_step!("worker_store_merge_states");
                        if let Some(started) = expansion_started {
                            expansion_time += started.elapsed();
                        }
                        let publication_started = diagnostics.then(Instant::now);
                        let Some(search_level::Batch {
                            candidates,
                            mut sources,
                        }) = search_level::candidates(explorer, &mut graph, expanded_level)
                        else {
                            break;
                        };
                        spec_step!("search_level_candidates");
                        if search_lifecycle::parity_decided(
                            explorer,
                            &graph,
                            options,
                            spec,
                            frontier[0].0,
                        ) {
                            for source in &sources {
                                search_level::sites_of(&mut graph, source);
                            }
                            break 'levels;
                        }
                        let mut candidates = match ordered_level::order(
                            &mut graph,
                            options,
                            &seen,
                            uses_keys,
                            memory_limit,
                            &mut retained,
                            batch_publication,
                            candidates,
                        ) {
                            Ok(candidates) => candidates,
                            Err(error) => {
                                graph.error = Some(engine_error(explorer, error));
                                break;
                            }
                        };
                        let mut checks = new_state_checks::<ALWAYS>(
                            explorer,
                            scenario,
                            &candidates,
                            &properties,
                            graph.deadline,
                            workers,
                        );
                        checks_evaluated += checks.iter().flatten().count();
                        let frontier_states =
                            ordered_level::sources(&frontier, batch.clone(), &mut retained);
                        let mut prepared_edges = ordered_level::prepare::<PARALLEL>(
                            explorer,
                            scenario,
                            &mut candidates,
                            &frontier_states,
                            &frontier,
                            &fairness_conditions,
                            options,
                            memory_limit,
                            (graph.deadline, started, limit),
                            batch_publication.then_some(&mut *edge_pool),
                        );
                        if let Some(split) = &mut retained.ordered {
                            split.prepared(&prepared_edges);
                        }
                        spec_step!("parallel_publication_prepare");
                        macro_rules! publish_candidates {
                            ($prepared:literal) => {
                                ordered_publish::publish::<$prepared, ALWAYS>(
                                    explorer,
                                    scenario,
                                    jobs,
                                    options,
                                    started,
                                    limit,
                                    symmetry,
                                    &mut graph,
                                    &seen,
                                    uses_keys,
                                    memory_limit,
                                    needs_liveness,
                                    has_view,
                                    safety_properties,
                                    &step_property_expressions,
                                    &fairness_conditions,
                                    &frontier_states,
                                    &mut predecessors,
                                    &mut level_edges,
                                    &mut fairness_cache,
                                    &mut label_ids,
                                    &mut probe,
                                    &mut retained,
                                    &mut next_frontier,
                                    candidates,
                                    &mut sources,
                                    &mut checks,
                                    &mut prepared_edges,
                                    &mut stop_now,
                                    seams,
                                    disk_frontier,
                                )
                            };
                        }
                        if PARALLEL && prepared_edges.is_some() {
                            publish_candidates!(true);
                        } else {
                            publish_candidates!(false);
                        }
                        drop(frontier_states);
                        if let Some(split) = &mut retained.ordered {
                            split.release_batch();
                        }
                        if !batch_publication {
                            let last = next_frontier.is_empty() && !stop_now;
                            ordered_level::end_liveness_level(
                                explorer,
                                &mut graph,
                                watch,
                                (source_end, last),
                                seams,
                            );
                        }
                        spec_step!("ordered_search_run_published");
                        if let Some(started) = publication_started {
                            publication_time += started.elapsed();
                        }
                        published_batches += 1;
                        if batch_publication {
                            ordered_level::release_batch(
                                &mut predecessors,
                                &mut level_edges,
                                seams.cache_lengths,
                            );
                            let before = crate::observe::engine_log_on()
                                .then(|| estimated_graph_bytes(&graph, &seen, retained));
                            let freed = ordered_level::release_sources(
                                &mut frontier,
                                batch.clone(),
                                &graph.states,
                                &mut retained,
                            );
                            if resident && ordered_disk::active(disk_frontier, &graph.states) {
                                ordered_disk::drop_resident(
                                    &mut frontier,
                                    batch.end,
                                    &mut next_frontier,
                                    &mut retained,
                                );
                                resident = false;
                            }
                            crate::observe::engine_event("ordered_batch_published", || {
                                serde_json::json!({
                                    "batch": published_batches,
                                    "released": batch.len(),
                                    "released_bytes": freed,
                                    "estimate_before_release": before,
                                    "estimate_after_release": before.map(|_| {
                                        estimated_graph_bytes(&graph, &seen, retained)
                                    }),
                                })
                            });
                            if seams.cancel_after(published_batches) {
                                graph.incomplete = true;
                            }
                            if seams.batch(published_batches, graph.states.len()) {
                                seams.stop(explorer, &mut graph, options, started, limit, "batch");
                            }
                        } else if seams.cache_lengths {
                            ordered_level::note_caches(&predecessors, &level_edges);
                        }
                        if ordered_level::stopped(&graph, stop_now) {
                            break;
                        }
                    }
                    if ordered_level::stopped(&graph, stop_now) {
                        break;
                    }
                    if batch_publication {
                        let last = next_frontier.is_empty();
                        ordered_level::end_liveness_level(
                            explorer,
                            &mut graph,
                            watch,
                            (source_end, last),
                            seams,
                        );
                    }
                    let Some(next) =
                        search_lifecycle::next_frontier(&graph, stop_now, next_frontier)
                    else {
                        break;
                    };
                    frontier = Arc::new(next);
                    spec_step!("search_lifecycle_next_frontier", count = frontier.len());
                }
                spec_step!("worker_search_run_return", stopped = !frontier.is_empty());
                if explorer.diag_check_stats {
                    crate::observe::engine_event(
                        "store_checks",
                        || serde_json::json!({ "evaluated": checks_evaluated, "skipped": 0 }),
                    );
                }
                ordered_level::finish_run(
                    explorer,
                    &mut graph,
                    &seen,
                    &frontier,
                    memory_limit,
                    needs_liveness,
                    diagnostics.then_some((expansion_time, publication_time)),
                    watch,
                    seams,
                );
                graph
            };
            with_pool(explorer, scenario, spec, workers, &seen, symmetry, run)
        },
    )
}

fn new_state_checks<'a, const ALWAYS: bool>(
    explorer: &Explorer<'a>,
    scenario: &str,
    candidates: &[(usize, successor::Successor<'a>)],
    properties: &[(String, String, ExprId)],
    deadline: Option<Instant>,
    workers: usize,
) -> Vec<Option<ordered_checks::StateChecks>> {
    let mut claims = HashSet::default();
    let picked: Vec<usize> = candidates
        .iter()
        .enumerate()
        .filter(|(_, (_, successor))| {
            successor.claim.id().is_none() && claims.insert(Arc::as_ptr(&successor.claim))
        })
        .map(|(index, _)| index)
        .collect();
    let states: Vec<&EncodedState> = picked
        .iter()
        .map(|&index| &candidates[index].1.encoded)
        .collect();
    let mut checked = ordered_checks::evaluate_all::<ALWAYS>(
        explorer, scenario, &states, properties, deadline, workers,
    )
    .into_iter();
    let mut checks: Vec<Option<ordered_checks::StateChecks>> =
        candidates.iter().map(|_| None).collect();
    for index in picked {
        checks[index] = checked.next();
    }
    checks
}

#[allow(clippy::too_many_arguments)]
fn initial_checks<'a, const ALWAYS: bool>(
    explorer: &Explorer<'a>,
    scenario: &str,
    jobs: &[Job],
    options: &Options,
    graph: &mut Graph<'a>,
    frontier: &Arc<Vec<(usize, EncodedState)>>,
    properties: &[(String, String, ExprId)],
    workers: usize,
    at_limit: bool,
) -> bool {
    if at_limit {
        return false;
    }
    let states: Vec<&EncodedState> = frontier.iter().map(|(_, state)| state).collect();
    let checked = ordered_checks::evaluate_all::<ALWAYS>(
        explorer,
        scenario,
        &states,
        properties,
        graph.deadline,
        workers,
    );
    for ((id, _), checks) in frontier.iter().zip(checked) {
        if ordered_checks::apply::<ALWAYS>(scenario, jobs, options, graph, *id, checks) {
            return true;
        }
    }
    false
}
