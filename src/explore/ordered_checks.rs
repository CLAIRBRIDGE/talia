use super::*;

pub(super) struct StateChecks {
    structural: Result<bool, RuntimeError>,
    properties: Result<Vec<String>, RuntimeError>,
    timed_out: bool,
}

#[allow(unused_mut)]
pub(super) fn evaluate<'a, const ALWAYS: bool>(
    explorer: &Explorer<'a>,
    scenario: &str,
    state: &EncodedState,
    properties: &[(String, String, ExprId)],
    mut deadline: Option<Instant>,
) -> StateChecks {
    let state = state.decode_in(explorer);
    let mut environment = match explorer.scenario_environment(scenario) {
        Ok(environment) => environment,
        Err(error) => {
            return StateChecks {
                structural: Err(error.clone()),
                properties: Err(error),
                timed_out: false,
            };
        }
    };
    let structural = explorer.structural(&state, &mut environment);
    let mut found = Vec::new();
    let mut cache = eval_cache::CacheLease::new();
    for (name, kind, expression) in properties {
        if !ALWAYS && deadline.is_some_and(|deadline| Instant::now() >= deadline) {
            return StateChecks {
                structural,
                properties: Ok(found),
                timed_out: true,
            };
        }
        let value = match explorer.eval_bool_cached(
            *expression,
            Some(&state),
            &mut environment,
            &mut cache,
        ) {
            Ok(value) => value,
            Err(error) if error.stop.is_none() && ALWAYS && kind == "stopped_always" => {
                found.push(format!("{name}\0"));
                continue;
            }
            Err(error) => {
                return StateChecks {
                    structural,
                    properties: Err(error),
                    timed_out: false,
                };
            }
        };
        if (kind == "reach" && value)
            || ((kind == "invariant" || (ALWAYS && kind == "stopped_always")) && !value)
        {
            found.push(name.clone());
        }
        #[cfg(test)]
        if ALWAYS {
            search_setup::always_stop::observe_inputs(
                explorer,
                &state,
                &environment,
                &cache,
                kind,
                &mut deadline,
            );
        }
    }
    StateChecks {
        structural,
        properties: Ok(found),
        timed_out: deadline.is_some_and(|deadline| Instant::now() >= deadline),
    }
}

pub(super) fn evaluate_all<'a, const ALWAYS: bool>(
    explorer: &Explorer<'a>,
    scenario: &str,
    states: &[&EncodedState],
    properties: &[(String, String, ExprId)],
    deadline: Option<Instant>,
    workers: usize,
) -> Vec<StateChecks> {
    let check = |chunk: &[&EncodedState]| {
        explorer.with_worker_caches(|| {
            chunk
                .iter()
                .map(|state| evaluate::<ALWAYS>(explorer, scenario, state, properties, deadline))
                .collect::<Vec<_>>()
        })
    };
    #[cfg(feature = "native")]
    if workers > 1 && states.len() >= 64 {
        let size = states.len().div_ceil(workers);
        return thread::scope(|scope| {
            let handles: Vec<_> = states
                .chunks(size)
                .map(|chunk| {
                    (
                        chunk,
                        trace::spawn_native(scope, "talia-native-check", move || check(chunk)),
                    )
                })
                .collect();
            handles
                .into_iter()
                .flat_map(|(chunk, handle)| match handle {
                    Some(handle) => handle.join().expect("native check worker finished"),
                    None => check(chunk),
                })
                .collect()
        });
    }
    let _ = workers;
    check(states)
}

pub(super) fn apply<const ALWAYS: bool>(
    scenario: &str,
    jobs: &[Job],
    options: &Options,
    graph: &mut Graph<'_>,
    id: usize,
    checks: StateChecks,
) -> bool {
    let mut stop_now = false;
    match checks.structural {
        Ok(false) if graph.structural_failure.is_none() => {
            graph.structural_failure = Some(id);
            if options.stop_at_first
                && let Some(job) = jobs
                    .iter()
                    .find(|job| job.scenario == scenario && job.kind == "structural")
            {
                stop_now = search_lifecycle::stop_job(graph, options, job);
            }
        }
        Err(error) => return fail(options, graph, id, error),
        _ => {}
    }
    match checks.properties {
        Ok(names) => {
            let mut properties_stopped = false;
            for name in names {
                if properties_stopped
                    && !graph
                        .stopped_always
                        .contains_key(name.trim_end_matches('\0'))
                {
                    continue;
                }
                if ALWAYS && !search_setup::always_stop::publish(graph, &name) {
                    continue;
                }
                graph.properties.entry(name.clone()).or_insert(id);
                if options.stop_at_first
                    && graph.stopped_job.is_none()
                    && let Some(job) = jobs.iter().find(|job| {
                        job.scenario == scenario
                            && job.property == name
                            && (!ALWAYS || job.kind != "temporal")
                    })
                {
                    stop_now = search_lifecycle::stop_job(graph, options, job);
                    if stop_now {
                        if !ALWAYS {
                            break;
                        }
                        properties_stopped = true;
                    }
                }
            }
        }
        Err(error) => return fail(options, graph, id, error),
    }
    if checks.timed_out {
        graph.timed_out = true;
        return true;
    }
    stop_now
}

fn fail(options: &Options, graph: &mut Graph<'_>, id: usize, error: RuntimeError) -> bool {
    if let Some(stop) = error.stop {
        stop.record(graph);
        return true;
    }
    super::worker_search::stop_trace::error_at_state(
        options,
        super::worker_search::stop_trace::ErrorKind::Check,
        id,
        || error.to_string(),
    );
    graph.error_rank = Some(graph_read::check_rank(graph, id));
    graph.error = Some(error);
    true
}
