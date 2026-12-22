use super::*;
#[path = "always_stop.rs"]
pub(super) mod always_stop;
#[path = "initial_encoding.rs"]
mod initial_encoding;
#[path = "search_finish.rs"]
mod search_finish;
pub(super) use search_finish::{finish, seals_log};
#[path = "search_helpers.rs"]
mod helpers;
use helpers::stopped_or_failed;
pub(super) use helpers::{capture_state, view_probe_for};

pub(super) struct Prepared<'a> {
    pub graph: Graph<'a>,
    pub initial_frontier: Vec<(usize, EncodedState)>,
    pub seen: memory::CliTable,
    pub needs_liveness: bool,
    pub fairness_conditions: Vec<liveness::FairCondition<'a>>,
    pub property_expressions: Vec<(String, String, ExprId)>,
    pub step_property_expressions: Vec<(String, ExprId, bool)>,
    pub uses_keys: bool,
    pub has_view: bool,
    pub has_constraints: bool,
    pub worker_path: bool,
    pub at_once: bool,
    pub initial_ids: Vec<(Fingerprint, u32)>,
}

#[expect(
    clippy::result_large_err,
    reason = "Return the partial graph on a setup failure without requiring an extra allocation"
)]
pub(super) fn prepare<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    jobs: &[Job],
    symmetry: Option<&SymmetryGroup>,
    options: &Options,
    started: Instant,
    limit: Option<ExploreLimit<'_>>,
) -> Result<Prepared<'a>, Graph<'a>> {
    crate::trace::close_memory_stop_note();
    let stop = StopContext::new(options, started, limit);
    let spec = &jobs[0].spec;
    let (state_constraints, action_constraints, view) = explorer.spec_clauses(spec);
    let has_constraints = !state_constraints.is_empty() || !action_constraints.is_empty();
    let has_view = view.is_some();
    let uses_keys = (symmetry.is_some() || has_view || has_constraints) && !options.fingerprint;
    let constraint_counts = state_constraints
        .iter()
        .map(|constraint| (explorer.model.symbol(*constraint).source_name.clone(), 0))
        .collect();
    let graph_symmetry = symmetry.cloned();
    let prepared_metadata =
        memory::PreparedMetadata::new(&constraint_counts, graph_symmetry.as_ref(), symmetry);
    let mut graph = Graph {
        arena: explorer.arena,
        capture: options
            .graph
            .then(|| graph_capture::Capture::new(explorer, options.graph_limit)),
        initial_count: 0,
        states: if options.fingerprint {
            StateTable::fingerprints()
        } else {
            StateTable::new()
        },
        keys: StateTable::new(),
        parents: ParentTable::Memory(Vec::new()),
        adjacency: vec![],
        fairness_adjacency: vec![],
        edge_heap_bytes: 0,
        edges: vec![],
        labels: vec![],
        transitions: 0,
        transitions_by_site: SiteCounts::new(explorer),
        structural_failure: None,
        deadlock: None,
        properties: HashMap::default(),
        stopped_always: HashMap::default(),
        step_properties: HashMap::default(),
        error: None,
        error_rank: None,
        body_fault: Default::default(),
        incomplete: false,
        timed_out: false,
        interrupted: false,
        configured_memory_stop: None,
        liveness_cut: false,
        state_bytes: 0,
        shared_bytes: 0,
        deadline: stop.deadline(),
        liveness_poll: !options.disabled_optimizations.liveness_poll,
        atom_workers: options.workers,
        liveness_deadline: std::sync::OnceLock::new(),
        liveness_reserve: !options.disabled_optimizations.liveness_reserve,
        liveness_product: !options.disabled_optimizations.liveness_product,
        scenario: scenario.to_string(),
        fingerprint_only: options.fingerprint,
        longest_key: Arc::default(),
        stopped_job: None,
        symmetry: graph_symmetry,
        spill: None,
        constraint_counts,
        prepared_metadata,
        constraint_stopped: HashSet::default(),
        action_stopped: HashSet::default(),
        view_witness: None,
        liveness_atoms: None,
        edge_rows_dropped: false,
    };
    if let Some(cause) = stop
        .cause(graph.deadline, false)
        .or_else(|| stop.state_limit(0))
    {
        cause.record(&mut graph);
        return Err(graph);
    }
    let diag_started = crate::observe::engine_log_on().then(Instant::now);
    let initial_states = match explorer.initial_states(scenario) {
        Ok(states) => states,
        Err(error) => return Err(stopped_or_failed(graph, error, "generate")),
    };
    let initial_states_ms = diag_started.map(|start| start.elapsed().as_secs_f64() * 1000.0);
    let needs_liveness = jobs
        .iter()
        .any(|job| job.scenario == scenario && super::options::checks_liveness(job));
    let worker_path = search::takes_worker_path(explorer, jobs, options, needs_liveness, has_view);
    let mut seen = if options.fingerprint && worker_path {
        Visited::flat_layout(
            options.visited_shards,
            !options.disabled_optimizations.dense_seen,
        )
    } else {
        Visited::with_shards(options.visited_shards, !options.fingerprint)
    };
    if seen.is_flat() && super::optimize::parts_scheme(scenario, options, symmetry.is_some()) {
        let arity = initial_states.first().map_or(0, |state| state.0.len());
        seen.longest_key = Arc::new(LongestKey::for_parts(
            has_constraints,
            arity.max(usize::from(has_view)),
        ));
    }
    let view_probe = view_probe_for(explorer, jobs, options, has_view);
    let edge_choice = (worker_path && (options.graph || needs_liveness || view_probe))
        .then(|| super::optimize::edge_targets_at_once(scenario, options, view_probe));
    if worker_path && edge_choice.is_none() && (options.deterministic || options.tlc_parity) {
        super::optimize::numbering_choice(
            scenario,
            options,
            search::at_once_engine(options, needs_liveness),
        );
    }
    let at_once = edge_choice == Some(true)
        && (needs_liveness || options.graph || view_probe)
        && search::at_once_engine(options, needs_liveness);
    let claim_route = at_once
        || (worker_path
            && edge_choice.is_none()
            && super::optimize::sorted_reason(options, false).is_none()
            && search::at_once_engine(options, false));
    if claim_route && seen.is_flat() {
        seen.enable_flat_ids();
    }
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    super::codec_sites::log_field_names(explorer, scenario);
    if worker_path {
        super::optimize::direct_io_choice(scenario, options);
    }
    seen.set_entry_lookup(!options.disabled_optimizations.visited_entry);
    let seen = memory::CliTable::new(seen);
    graph.longest_key = Arc::clone(&seen.longest_key);
    seen.set_spill_io(!options.disabled_optimizations.spill_io);
    let fairness_conditions = if needs_liveness {
        match liveness::fairness(explorer, scenario, spec) {
            Ok((conditions, _)) => conditions,
            Err(error) => return Err(stopped_or_failed(graph, error, "fairness")),
        }
    } else {
        vec![]
    };
    graph.stopped_always = jobs
        .iter()
        .filter(|job| job.scenario == scenario && always_stop::body(explorer, job).is_some())
        .map(|job| (job.property.clone(), true))
        .collect();
    if needs_liveness {
        graph.liveness_atoms = liveness::prepare_atoms(
            explorer,
            jobs,
            scenario,
            graph.symmetry.is_some(),
            options,
            fairness_conditions.len(),
        );
        let keeper = if graph.liveness_atoms.is_none() {
            Some("no prepared facts (symmetry, the liveness-search switch, or no spill folder)")
        } else if fairness_conditions.len() > liveness::TAKEN_BITS {
            Some("more fair conditions than flag bits")
        } else if liveness::keep_rows_for_check() {
            Some("the comparison of TALIA_CHECK_LIVENESS_ATOMS")
        } else if has_view {
            Some("the view replay")
        } else if options.graph {
            Some("--graph")
        } else if options.deterministic {
            Some("--deterministic")
        } else if options.tlc_parity {
            Some("--tlc-parity")
        } else if jobs.iter().any(|job| {
            job.scenario == scenario
                && job
                    .refinement
                    .as_ref()
                    .is_some_and(|refinement| !refinement.fairness.is_empty())
        }) {
            Some("refinement with fairness")
        } else {
            None
        };
        graph.edge_rows_dropped = keeper.is_none();
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        crate::observe::engine_event("liveness_rows", || {
            serde_json::json!({
                "scenario": scenario,
                "kept": keeper.is_some(),
                "reader": keeper,
            })
        });
    }
    let mut initial_frontier = Vec::new();
    let mut initial_ids = Vec::new();
    let fingerprinter = |key: &EncodedState, state: &EncodedState| {
        initial_encoding::known(&seen, has_constraints, key, state)
    };
    let fingerprint: Option<initial_encoding::Fingerprinter<'_>> =
        seen.is_flat().then_some(&fingerprinter);
    let initial = match initial_encoding::encode(
        explorer,
        scenario,
        spec,
        has_constraints,
        symmetry,
        options,
        fingerprint,
        initial_states,
    ) {
        Ok(initial) => initial,
        Err(error) => return Err(stopped_or_failed(graph, error, "encode")),
    };
    for (attempt, (mut key, mut state, constraint_stopped, known)) in
        initial.into_iter().enumerate()
    {
        if let Err(error) = id_limit::state_id(graph.states.len()) {
            return Err(stopped_or_failed(
                graph,
                engine_error(explorer, error),
                "initial",
            ));
        }
        if attempt.is_multiple_of(64)
            && let Some(cause) = stop.cause(graph.deadline, false)
        {
            cause.record(&mut graph);
            return Err(graph);
        }
        let held = if seen.is_flat() {
            let (fingerprint, won) = if claim_route {
                let id = graph.states.len();
                match seen.insert_flat_with_id(&key, known.map(|k| k.fingerprint), &|| Some(id)) {
                    (fingerprint, Some((won, _))) => (fingerprint, won),
                    (fingerprint, None) => (fingerprint, false),
                }
            } else {
                seen.insert_flat(&key, known.map(|k| k.fingerprint))
            };
            if !won {
                continue;
            }
            initial_ids.push((fingerprint, graph.states.len() as u32));
            None
        } else {
            match seen.get(&key) {
                Ok((Some(_), _)) => continue,
                Ok((None, held)) => held.then(|| {
                    (key, state) = (key.settled(), state.settled());
                    key.clone()
                }),
                Err(error) => {
                    graph.error = Some(engine_error(explorer, error));
                    return Err(graph);
                }
            }
        };
        if let Some(cause) = stop.state_limit(graph.states.len()) {
            cause.record(&mut graph);
            return Err(graph);
        }
        if options.budget.as_ref().is_some_and(|b| !b.take_state()) {
            graph.incomplete = true;
            return Err(graph);
        }
        let id = graph.states.len();
        if !seen.is_flat()
            && let Err(error) = seen.insert(&key, id)
        {
            graph.error = Some(engine_error(explorer, error));
            return Err(graph);
        }
        let stored = if options.fingerprint {
            Row::Fingerprint(known.map_or_else(|| graph.longest_key.row(&state), |known| known.row))
        } else {
            Row::new(&state, false)
        };
        let stored_key = uses_keys.then_some(key);
        graph.count_row(&stored, stored_key.as_ref(), held.as_ref());
        if let Err(error) = push_spilled_state(&mut graph, stored, stored_key, NO_INDEX) {
            graph.error = Some(engine_error(explorer, error));
            return Err(graph);
        }
        graph.initial_count = graph.states.len();
        if let Err(error) = graph.parents.push(None) {
            graph.error = Some(engine_error(explorer, error));
            return Err(graph);
        }
        if constraint_stopped
            && graph.constraint_stopped.insert(id)
            && let Err(error) = count_stopped(explorer, scenario, spec, &mut graph, &state)
        {
            return Err(stopped_or_failed(graph, error, "constraints"));
        }
        capture_state(explorer, &mut graph, &state, constraint_stopped);
        if needs_liveness {
            graph.liveness_state(explorer, id, &state);
        }
        initial_frontier.push((id, state));
    }
    crate::observe::engine_event("search_route", || {
        let mut event =
            serde_json::json!({ "route": if worker_path { "worker" } else { "ordered" } });
        if let Some(at_once) = edge_choice {
            event["edge_targets"] = if at_once { "at once" } else { "sorted" }.into();
        }
        event
    });
    if let Some(start) = diag_started {
        crate::observe::engine_event("initial", || {
            serde_json::json!({
                "scenario": scenario,
                "states": graph.initial_count,
                "generate_ms": crate::observe::ms_of(initial_states_ms.unwrap()),
                "prepare_ms": crate::observe::ms_of(
                    start.elapsed().as_secs_f64() * 1000.0 - initial_states_ms.unwrap()
                ),
            })
        });
    }
    for job in jobs
        .iter()
        .filter(|job| job.scenario == scenario && job.kind == "refinement")
    {
        let refinement = job.refinement.as_ref().expect("refinement job metadata");
        let expression = explorer
            .model
            .symbols
            .iter()
            .position(|symbol| symbol.source_name == refinement.init)
            .and_then(|index| match explorer.definitions[index] {
                Some(DefinitionKind::Value(expression)) => Some(*expression),
                _ => None,
            })
            .expect("refinement init operator");
        for (id, encoded) in &initial_frontier {
            if id.is_multiple_of(64)
                && let Some(cause) = stop.cause(graph.deadline, false)
            {
                cause.record(&mut graph);
                return Err(graph);
            }
            let mut environment = match explorer.scenario_environment(scenario) {
                Ok(environment) => environment,
                Err(error) => {
                    return Err(stopped_or_failed(graph, error, "refinement"));
                }
            };
            match explorer.eval_bool(
                expression,
                Some(&encoded.decode_in(explorer)),
                &mut environment,
            ) {
                Ok(true) => {}
                Ok(false) => {
                    graph.properties.entry(job.property.clone()).or_insert(*id);
                }
                Err(error) => {
                    return Err(stopped_or_failed(graph, error, "refinement"));
                }
            }
        }
    }
    let mut property_expressions: Vec<_> = jobs
        .iter()
        .filter(|job| {
            job.scenario == scenario
                && !job.step
                && matches!(job.kind.as_str(), "invariant" | "reach")
        })
        .filter_map(|job| {
            let operator = job.checked_property();
            explorer
                .model
                .symbols
                .iter()
                .position(|symbol| symbol.source_name == operator)
                .and_then(|index| match explorer.definitions[index] {
                    Some(DefinitionKind::Value(expression) | DefinitionKind::Reach(expression)) => {
                        Some((job.property.clone(), job.kind.clone(), *expression))
                    }
                    _ => None,
                })
        })
        .collect();
    if !graph.stopped_always.is_empty() {
        property_expressions.extend(jobs.iter().filter_map(|job| {
            (job.scenario == scenario)
                .then(|| always_stop::body(explorer, job))
                .flatten()
                .map(|body| (job.property.clone(), "stopped_always".into(), body))
        }));
    }
    let step_property_expressions: Vec<_> = jobs
        .iter()
        .filter(|job| job.scenario == scenario && job.step)
        .filter_map(|job| {
            let operator = job.checked_property();
            explorer
                .model
                .symbols
                .iter()
                .position(|symbol| symbol.source_name == operator)
                .and_then(|index| match explorer.definitions[index] {
                    Some(DefinitionKind::Value(expression)) => Some((
                        job.property.clone(),
                        *expression,
                        job.names.is_mapped_assert_job(&job.property),
                    )),
                    _ => None,
                })
        })
        .collect();
    if worker_path {
        graph
            .prepared_metadata
            .set_worker_properties(&property_expressions, &step_property_expressions);
    }
    Ok(Prepared {
        graph,
        initial_frontier,
        seen,
        needs_liveness,
        fairness_conditions,
        property_expressions,
        step_property_expressions,
        uses_keys,
        has_view,
        has_constraints,
        worker_path,
        at_once,
        initial_ids,
    })
}

pub(super) fn count_stopped(
    explorer: &Explorer<'_>,
    scenario: &str,
    spec: &str,
    graph: &mut Graph<'_>,
    encoded: &EncodedState,
) -> Result<(), RuntimeError> {
    let state = encoded.decode_in(explorer);
    let mut environment = explorer.scenario_environment(scenario)?;
    let failed = explorer.failed_constraints(spec, &state, &mut environment)?;
    for name in failed {
        *graph
            .constraint_counts
            .get_mut(&name)
            .expect("reported constraint belongs to spec") += 1;
    }
    Ok(())
}
