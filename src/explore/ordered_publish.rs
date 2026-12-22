use super::*;
use crate::spec_trace::spec_step;

#[allow(clippy::too_many_arguments)]
pub(super) fn publish<'a, const PREPARED: bool, const ALWAYS: bool>(
    explorer: &Explorer<'a>,
    scenario: &str,
    jobs: &[Job],
    options: &Options,
    started: Instant,
    limit: Option<ExploreLimit<'_>>,
    symmetry: Option<&SymmetryGroup>,
    graph: &mut Graph<'a>,
    seen: &Visited,
    uses_keys: bool,
    memory_limit: Option<usize>,
    needs_liveness: bool,
    has_view: bool,
    _properties: &[(String, String, ExprId)],
    step_property_expressions: &[(String, ExprId, bool)],
    fairness_conditions: &[liveness::FairCondition<'a>],
    frontier_states: &HashMap<usize, &EncodedState>,
    predecessors: &mut HashMap<usize, State<'a>>,
    level_edges: &mut transition_counts::Counts,
    fairness_cache: &mut fairness_cache::Successors,
    label_ids: &mut HashMap<TransitionLabel<'a>, u32>,
    probe: &mut view_probe::ViewProbe<'a>,
    retained: &mut memory::FrontierBytes,
    next_frontier: &mut Vec<(usize, EncodedState)>,
    candidates: Vec<(usize, successor::Successor<'a>)>,
    sources: &mut std::collections::VecDeque<search_level::SourceEnd>,
    checks: &mut [Option<ordered_checks::StateChecks>],
    prepared_edges: &mut Option<Vec<parallel_publication::Prepared<'a>>>,
    stop_now: &mut bool,
    seams: &ordered_test::Seams,
    disk_frontier: bool,
) {
    let mut broke = false;
    let stop = StopContext::new(options, started, limit);
    let mut clock_stop = false;
    let mut current = None;
    'candidates: for (index, (id, successor)) in candidates.into_iter().enumerate() {
        while sources.front().is_some_and(|source| source.id < id) {
            let source = sources.pop_front().expect("a source before this candidate");
            if search_level::close_source(explorer, scenario, jobs, options, graph, source) {
                *stop_now = true;
                broke = true;
                break 'candidates;
            }
        }
        let first_for_source = current != Some(id);
        current = Some(id);
        if first_for_source
            && let Some(source) = sources.front()
            && source.id == id
            && search_level::record_deadlock(explorer, scenario, jobs, options, graph, source)
        {
            *stop_now = true;
            broke = true;
            break 'candidates;
        }
        if let Some(split) = &mut retained.ordered {
            split.take_candidate(&successor);
        }
        retained.total = retained
            .total
            .saturating_sub(search_lifecycle::candidate_bytes(&successor));
        let successor::Successor {
            key,
            encoded,
            transition,
            action_stopped,
            stopped,
            claim,
            held,
        } = successor;
        if seams.publication(graph.states.len()) {
            seams.stop(explorer, graph, options, started, limit, "publication");
            if graph.error.is_some() || graph.timed_out {
                clock_stop = graph.timed_out;
                broke = true;
                break 'candidates;
            }
        }
        if let Some(cause) = stop.cause(graph.deadline, false) {
            cause.record(graph);
            clock_stop = cause.is_clock(Some(stop));
            broke = true;
            break 'candidates;
        }
        let existing = claim.id();
        let (successor_id, new_state) = if let Some(existing) = existing {
            (existing, false)
        } else {
            if !search_lifecycle::take_state(options, limit, graph.states.len()) {
                graph.incomplete = true;
                {
                    broke = true;
                    break 'candidates;
                }
            }
            let successor_id = graph.states.len();
            if let Err(error) = id_limit::state_id(successor_id) {
                graph.error = Some(engine_error(explorer, error));
                {
                    broke = true;
                    break 'candidates;
                }
            }
            spec_step!(
                "ordered_search_run_id",
                target = fingerprint(encoded.as_bytes()).0,
                id = successor_id,
            );
            let stored = Row::new(&encoded, options.fingerprint);
            retained.push(&encoded, stored.state());
            if let Some(split) = &mut retained.ordered {
                split.admitting(&encoded);
            }
            match search_lifecycle::maybe_spill(
                graph,
                options,
                seen,
                uses_keys,
                memory_limit,
                *retained,
                stored.held_bytes(),
            ) {
                Ok(_) => {}
                Err(error) => {
                    graph.error = Some(engine_error(explorer, error));
                    {
                        broke = true;
                        break 'candidates;
                    }
                }
            }
            let stored_key = uses_keys.then(|| key.clone());
            let held = held.then_some(&key);
            graph.count_row(&stored, stored_key.as_ref(), held);
            if let Err(error) = push_spilled_state(graph, stored, stored_key, NO_INDEX) {
                graph.error = Some(engine_error(explorer, error));
                {
                    broke = true;
                    break 'candidates;
                }
            }
            spec_step!("ordered_search_run_push");
            seen.assign(&key, &claim, successor_id);
            observe_publication(successor_id, seen.key_fingerprint(&key));
            spec_step!("ordered_search_run_assign", id = successor_id);
            search_setup::capture_state(explorer, graph, &encoded, stopped);
            if needs_liveness {
                graph.liveness_state(explorer, successor_id, &encoded);
            }
            if action_stopped {
                graph.action_stopped.insert(successor_id);
            }
            if stopped {
                graph.constraint_stopped.insert(successor_id);
                if let Err(error) =
                    search_setup::count_stopped(explorer, scenario, &jobs[0].spec, graph, &encoded)
                {
                    graph.error = Some(error);
                    *stop_now = true;
                    break;
                }
            }
            (successor_id, true)
        };
        if !new_state {
            let ids = (successor_id, id);
            probe.compare(explorer, scenario, graph, ids, &encoded, &transition);
        }
        let captures = graph.capture.as_ref().is_some_and(|c| c.collecting());
        let needs_label = new_state || needs_liveness || captures || transition.assertion.is_some();
        let mut label_id = needs_label
            .then(|| transitions::intern_label(&transition, &mut graph.labels, label_ids));
        if captures && let Some(capture) = graph.capture.as_mut() {
            capture.edge(explorer, &graph.labels, id, successor_id, label_id.unwrap());
        }
        if let Some(assertion) = transition.assertion {
            if new_state {
                if let Err(error) = graph.parents.push(None) {
                    graph.error = Some(engine_error(explorer, error));
                    {
                        broke = true;
                        break 'candidates;
                    }
                }
                let on_disk = ordered_disk::active(disk_frontier, &graph.states);
                ordered_disk::enqueue(next_frontier, successor_id, encoded, on_disk, retained);
                spec_step!("ordered_search_run_enqueue", id = successor_id);
                if let Some(checked) = checks[index].take()
                    && ordered_checks::apply::<ALWAYS>(
                        scenario,
                        jobs,
                        options,
                        graph,
                        successor_id,
                        checked,
                    )
                {
                    clock_stop = graph.timed_out && !graph.incomplete;
                    broke = true;
                    break 'candidates;
                }
            }
            let name = explorer.model.assertions[assertion].name.clone();
            graph
                .step_properties
                .entry(name.clone())
                .or_insert_with(|| StepWitness {
                    source: id,
                    successor: transition.successor.clone(),
                    label: label_id.unwrap(),
                });
            if options.stop_at_first
                && graph.stopped_job.is_none()
                && let Some(job) = jobs.iter().find(|job| {
                    job.scenario == scenario && job.kind == "assert" && job.property == name
                })
            {
                *stop_now = search_lifecycle::stop_job(graph, options, job);
            }
            if *stop_now {
                {
                    broke = true;
                    break 'candidates;
                }
            }
            continue;
        }
        if level_edges.insert(id, successor_id) {
            graph.transitions += 1;
        }
        if new_state
            && let Err(error) = graph.parents.push(Some(Parent::new(id, label_id.unwrap())))
        {
            graph.error = Some(engine_error(explorer, error));
            {
                broke = true;
                break 'candidates;
            }
        }
        if new_state
            && let Some(checked) = checks[index].take()
            && ordered_checks::apply::<ALWAYS>(
                scenario,
                jobs,
                options,
                graph,
                successor_id,
                checked,
            )
        {
            clock_stop = graph.timed_out && !graph.incomplete;
            broke = true;
            break 'candidates;
        }
        let changed = encoded != *frontier_states[&id];
        if step_property_expressions
            .iter()
            .any(|(_, _, every_step)| changed || *every_step)
        {
            let before = predecessor(explorer, predecessors, id, frontier_states[&id]);
            let mut environment = match explorer.scenario_environment(scenario) {
                Ok(environment) => environment,
                Err(error) => {
                    graph.error = Some(error);
                    {
                        broke = true;
                        break 'candidates;
                    }
                }
            };
            for (name, expression, every_step) in step_property_expressions {
                if !changed && !every_step {
                    continue;
                }
                match explorer.eval_step_bool(
                    *expression,
                    before,
                    &transition.successor,
                    &mut environment,
                ) {
                    Ok(true) => {}
                    Ok(false) => {
                        let witness_label = *label_id.get_or_insert_with(|| {
                            transitions::intern_label(&transition, &mut graph.labels, label_ids)
                        });
                        graph
                            .step_properties
                            .entry(name.clone())
                            .or_insert_with(|| StepWitness {
                                source: id,
                                successor: transition.successor.clone(),
                                label: witness_label,
                            });
                        if options.stop_at_first
                            && graph.stopped_job.is_none()
                            && let Some(job) = jobs
                                .iter()
                                .find(|job| job.scenario == scenario && job.property == *name)
                        {
                            *stop_now = search_lifecycle::stop_job(graph, options, job);
                        }
                    }
                    Err(error) => {
                        graph.error_rank = Some(id + 1);
                        graph.error = Some(error);
                        {
                            broke = true;
                            break 'candidates;
                        }
                    }
                }
            }
        }
        if needs_liveness {
            let prepared = if PREPARED {
                prepared_edges
                    .as_mut()
                    .and_then(|edges| edges[index].take())
            } else {
                None
            };
            if let Some(split) = &mut retained.ordered {
                split.take_prepared(prepared.as_ref());
            }
            let edge = prepared.unwrap_or_else(|| {
                parallel_publication::edge(
                    explorer,
                    scenario,
                    predecessor(explorer, predecessors, id, frontier_states[&id]),
                    &transition.successor,
                    &graph.labels[label_id.unwrap() as usize].instances,
                    fairness_conditions,
                    id,
                    &encoded,
                    fairness_cache,
                )
            });
            let edge_id = match graph.next_edge(id) {
                Ok(edge_id) => edge_id,
                Err(error) => {
                    graph.error = Some(engine_error(explorer, error));
                    {
                        broke = true;
                        break 'candidates;
                    }
                }
            };
            let parallel_publication::Edge {
                changed_variables,
                fairness_instances,
            } = match edge {
                Ok(edge) => edge,
                Err(error) => {
                    graph.error = Some(error);
                    {
                        broke = true;
                        break 'candidates;
                    }
                }
            };
            let representative = match symmetry {
                Some(_) if !new_state => match graph_state(explorer, graph, successor_id) {
                    Ok(state) => Some(state),
                    Err(error) => {
                        graph.error = Some(error);
                        {
                            broke = true;
                            break 'candidates;
                        }
                    }
                },
                _ => None,
            };
            let row = GraphEdge {
                target: u32::try_from(successor_id).expect("native state count exceeds u32"),
                changes_state: encoded != *frontier_states[&id],
                changed_variables,
                transition: label_id,
                fairness_instances,
                concrete_successor: has_view.then(|| encoded.on_heap()),
                permutation: symmetry.map_or(0, |group| {
                    let representative =
                        representative.unwrap_or_else(|| transition.successor.clone());
                    group.transporter(&representative, &transition.successor, &encoded)
                }),
            };
            let step = (frontier_states[&id], &encoded);
            graph.push_edge(explorer, (id, edge_id), row, fairness_conditions, step);
        }
        if new_state {
            let on_disk = ordered_disk::active(disk_frontier, &graph.states);
            ordered_disk::enqueue(next_frontier, successor_id, encoded, on_disk, retained);
            spec_step!("ordered_search_run_enqueue", id = successor_id);
        }
        if *stop_now {
            broke = true;
            break 'candidates;
        }
    }
    if broke {
        if let Some(source) = sources.front()
            && Some(source.id) == current
        {
            search_level::sites_of(graph, source);
        }
        if clock_stop && !graph.interrupted && graph.error.is_none() && graph.stopped_job.is_none()
        {
            search_level::record_pending_error(options, graph, sources);
        }
    } else {
        while let Some(source) = sources.pop_front() {
            if search_level::close_source(explorer, scenario, jobs, options, graph, source) {
                *stop_now = true;
                break;
            }
        }
    }
}

fn observe_publication(id: usize, fp: Fingerprint) {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if *ENABLED.get_or_init(|| crate::test_hook!("PUBLICATION_ORDER").as_deref() == Ok("1")) {
        crate::observe::engine_event(
            "observed_publication",
            || serde_json::json!({"id": id, "fp": [fp.0, fp.1], "path": "ordered"}),
        );
    }
}
