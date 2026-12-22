use super::*;

struct SimulationScenario {
    violations: HashMap<String, Trace>,
    error: Option<RuntimeError>,
    constraint_stopped: BTreeMap<String, HashSet<EncodedState>>,
}

impl SimulationRng {
    pub(super) fn new(seed: u64) -> Self {
        Self(seed ^ 0x9e3779b97f4a7c15)
    }

    pub(super) fn next(&mut self, upper: usize) -> usize {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545f4914f6cdd1d) as usize) % upper
    }
}

pub(super) fn simulate<'a>(
    explorer: &Explorer<'a>,
    checked: &Checked,
    jobs: &[Job],
    options: &SimulationOptions,
    run: &Options,
) -> Report {
    let scenarios: BTreeSet<_> = jobs
        .iter()
        .map(|job| (job.scenario.clone(), job.spec.clone()))
        .collect();
    let mut results = BTreeMap::new();
    for (scenario_index, (scenario, spec)) in scenarios.into_iter().enumerate() {
        let mut result = SimulationScenario {
            violations: HashMap::default(),
            error: None,
            constraint_stopped: BTreeMap::new(),
        };
        let initial = match explorer.initial_states(&scenario) {
            Ok(initial) => initial,
            Err(error) => {
                result.error = Some(error);
                results.insert((scenario, spec), result);
                continue;
            }
        };
        let properties: Vec<_> = jobs
            .iter()
            .filter(|job| {
                job.scenario == scenario && job.spec == spec && job.kind == "invariant" && !job.step
            })
            .filter_map(|job| {
                explorer
                    .model
                    .symbols
                    .iter()
                    .position(|symbol| symbol.source_name == job.checked_property())
                    .and_then(|index| match explorer.definitions[index] {
                        Some(DefinitionKind::Value(expression)) => {
                            Some((job.property.clone(), *expression))
                        }
                        _ => None,
                    })
            })
            .collect();
        let step_properties: Vec<_> = jobs
            .iter()
            .filter(|job| job.scenario == scenario && job.spec == spec && job.step)
            .filter_map(|job| {
                explorer
                    .model
                    .symbols
                    .iter()
                    .position(|symbol| {
                        symbol.source_name == job.frame.as_deref().unwrap_or(&job.property)
                    })
                    .and_then(|index| match explorer.definitions[index] {
                        Some(DefinitionKind::Value(expression)) => {
                            Some((job.property.clone(), *expression))
                        }
                        _ => None,
                    })
            })
            .collect();
        let mut rng = SimulationRng::new(options.seed.wrapping_add(scenario_index as u64));
        'behaviors: for _ in 0..options.behaviors {
            if let Err(error) = explorer.poll_stop() {
                result.error = Some(error);
                break;
            }
            let mut states = vec![initial[rng.next(initial.len())].clone()];
            let mut transitions = Vec::new();
            let mut action_stopped = false;
            for _ in 0..=options.depth {
                if let Err(error) = explorer.poll_stop() {
                    result.error = Some(error);
                    break 'behaviors;
                }
                let state = states.last().unwrap();
                let mut environment = match explorer.scenario_environment(&scenario) {
                    Ok(environment) => environment,
                    Err(error) => {
                        result.error = Some(error);
                        break 'behaviors;
                    }
                };
                match explorer.structural(state, &mut environment) {
                    Ok(false) => {
                        result
                            .violations
                            .entry("<structural>".into())
                            .or_insert_with(|| simulation_trace(explorer, &states, &transitions));
                    }
                    Ok(true) => {}
                    Err(error) => {
                        result.error = Some(error);
                        break 'behaviors;
                    }
                }
                for (name, expression) in &properties {
                    match explorer.eval_bool(*expression, Some(state), &mut environment) {
                        Ok(false) => {
                            result.violations.entry(name.clone()).or_insert_with(|| {
                                simulation_trace(explorer, &states, &transitions)
                            });
                        }
                        Ok(true) => {}
                        Err(error) => {
                            result.error = Some(error);
                            break 'behaviors;
                        }
                    }
                }
                let failed_constraints =
                    match explorer.failed_constraints(&spec, state, &mut environment) {
                        Ok(failed) => failed,
                        Err(error) => {
                            result.error = Some(error);
                            break 'behaviors;
                        }
                    };
                if !failed_constraints.is_empty() {
                    let encoded = EncodedState::encode(state);
                    for constraint in failed_constraints {
                        result
                            .constraint_stopped
                            .entry(constraint)
                            .or_default()
                            .insert(encoded.clone());
                    }
                    break;
                }
                if action_stopped || transitions.len() == options.depth {
                    break;
                }
                let successors = match explorer.successors(&scenario, state) {
                    Ok(successors) => successors,
                    Err(error) => {
                        result.error = Some(error);
                        break 'behaviors;
                    }
                };
                let mut steps = Vec::new();
                for candidate in successors {
                    if let Err(error) = explorer.poll_work() {
                        result.error = Some(error);
                        break 'behaviors;
                    }
                    let Some(assertion) = candidate.assertion else {
                        steps.push(candidate);
                        continue;
                    };
                    let name = &explorer.model.assertions[assertion].name;
                    if !result.violations.contains_key(name) {
                        let mut reached = states.clone();
                        reached.push(candidate.successor.clone());
                        let mut taken = transitions.clone();
                        taken.push(candidate);
                        result
                            .violations
                            .insert(name.clone(), simulation_trace(explorer, &reached, &taken));
                    }
                }
                if steps.is_empty() {
                    break;
                }
                let transition = steps[rng.next(steps.len())].clone();
                match explorer.action_constraint_allows(
                    &spec,
                    state,
                    &transition.successor,
                    &mut environment,
                ) {
                    Ok(allowed) => action_stopped = !allowed,
                    Err(error) => {
                        result.error = Some(error);
                        break 'behaviors;
                    }
                }
                states.push(transition.successor.clone());
                transitions.push(transition);
                if states[states.len() - 2] != states[states.len() - 1] {
                    for (name, expression) in &step_properties {
                        match explorer.eval_step_bool(
                            *expression,
                            &states[states.len() - 2],
                            states.last().unwrap(),
                            &mut environment,
                        ) {
                            Ok(false) => {
                                result.violations.entry(name.clone()).or_insert_with(|| {
                                    simulation_trace(explorer, &states, &transitions)
                                });
                            }
                            Ok(true) => {}
                            Err(error) => {
                                result.error = Some(error);
                                break 'behaviors;
                            }
                        }
                    }
                }
            }
        }
        results.insert((scenario, spec), result);
    }
    let reports = jobs
        .iter()
        .map(|job| {
            let result = &results[&(job.scenario.clone(), job.spec.clone())];
            let expected = outcome_name(&job.expected).to_string();
            let cause = result.error.as_ref().and_then(|error| error.stop);
            if cause == Some(StopCause::Budget) {
                return check_budget::stopped(
                    job,
                    run.budget.as_ref().and_then(|b| b.details()),
                    None,
                );
            }
            if matches!(
                cause,
                Some(StopCause::Cancelled | StopCause::States | StopCause::Duration)
            ) {
                let mut report =
                    trace::interrupted_jobs(std::slice::from_ref(job), "native", None).remove(0);
                report.actual = Actual::NotChecked;
                report.error = Some("bounded preview incomplete".into());
                report.reason = None;
                return report;
            }
            if cause == Some(StopCause::Timeout) {
                return JobReport {
                    property: job.property.clone(),
                    kind: job.kind.clone(),
                    scenario: job.scenario.clone(),
                    spec: job.spec.clone(),
                    step: job.step,
                    source: job.span.clone(),
                    expected,
                    actual: Actual::Timeout,
                    matched: false,
                    trace: None,
                    error: Some("native simulation timed out".into()),
                    reason: None,
                    engine: "native".into(),
                    bound: Some(options.depth),
                    states: None,
                    transitions: None,
                    transitions_by_site: vec![],
                    diagnosis: None,
                    depends_on: vec![],
                    incomplete: None,
                    dependency_note: None,
                    symmetry: None,
                    view: None,
                    index_name: None,
                    index_results: vec![],
                    replay: None,
                };
            }
            if let Some(error) = &result.error {
                return JobReport {
                    property: job.property.clone(),
                    kind: job.kind.clone(),
                    scenario: job.scenario.clone(),
                    spec: job.spec.clone(),
                    step: job.step,
                    source: job.span.clone(),
                    expected,
                    actual: Actual::ToolError,
                    matched: false,
                    trace: None,
                    error: Some(error.to_string()),
                    reason: None,
                    engine: "native".into(),
                    bound: Some(options.depth),
                    states: None,
                    transitions: None,
                    transitions_by_site: vec![],
                    diagnosis: None,
                    depends_on: vec![],
                    incomplete: None,
                    dependency_note: None,
                    symmetry: None,
                    view: None,
                    index_name: None,
                    index_results: vec![],
                    replay: None,
                };
            }
            let violation = result.violations.get(&job.property);
            let actual = if violation.is_some() {
                Actual::Counterexample
            } else {
                Actual::NotViolatedInSimulation
            };
            let matched = actual != Actual::NotViolatedInSimulation && actual.name() == expected;
            JobReport {
                property: job.property.clone(),
                kind: job.kind.clone(),
                scenario: job.scenario.clone(),
                spec: job.spec.clone(),
                step: job.step,
                source: job.span.clone(),
                expected,
                actual,
                matched,
                trace: violation.cloned(),
                error: None,
                reason: None,
                engine: "native".into(),
                bound: Some(options.depth),
                states: None,
                transitions: None,
                transitions_by_site: vec![],
                diagnosis: None,
                depends_on: vec![],
                incomplete: None,
                dependency_note: None,
                symmetry: None,
                view: None,
                index_name: None,
                index_results: vec![],
                replay: None,
            }
        })
        .collect();
    let mut warnings = trace::fairness_warnings(checked);
    if let Some(warning) = explorer.integer_range.warning() {
        warnings.push(warning);
    }
    let mut constraint_totals = BTreeMap::<String, u64>::new();
    for result in results.values() {
        for (constraint, states) in &result.constraint_stopped {
            *constraint_totals.entry(constraint.clone()).or_default() += states.len() as u64;
        }
    }
    for job in jobs {
        for constraint in &job.constraints {
            constraint_totals.entry(constraint.clone()).or_default();
        }
    }
    Report {
        stopped: results.values().find_map(|result| {
            let cause = match result.error.as_ref()?.stop? {
                StopCause::Timeout => reporting::Stop::Timeout.cause(),
                StopCause::Budget | StopCause::Memory | StopCause::Signal => {
                    reporting::Stop::of_run(run).cause()
                }
                _ => return None,
            };
            Some(trace::Stopped { cause, fails: true })
        }),
        jobs: reports,
        warnings,
        bound: None,
        graph: None,
        graph_omitted: None,
        graph_dir: None,
        selection: None,
        comparison: None,
        names: checked.names.clone(),
        clauses: constraint_totals
            .into_iter()
            .map(|(name, count)| {
                format!(
                    "constraint {}: {count} states not expanded",
                    checked.names.display(&name)
                )
            })
            .collect(),
    }
}

pub(super) fn simulation_trace<'a>(
    explorer: &Explorer<'a>,
    states: &[State<'a>],
    transitions: &[Transition<'a>],
) -> Trace {
    let init_symbol = explorer
        .model
        .symbols
        .iter()
        .position(|symbol| symbol.source_name == "init")
        .map(SymbolId);
    let mut steps = vec![Step {
        index: 0,
        initial: true,
        action: trace::Action {
            name: "init".into(),
            arguments: vec![],
            source: init_symbol.map(|symbol| explorer.model.symbol(symbol).origin.clone()),
        },
        branch: None,
        changes: state_changes(explorer, None, &states[0]),
        mapped: None,
        fits: None,
    }];
    for (index, transition) in transitions.iter().enumerate() {
        let mut changes = state_changes(explorer, Some(&states[index]), &states[index + 1]);
        let branch = annotate_changes(explorer.checked, &transition.edge, &mut changes);
        steps.push(Step {
            index: index + 1,
            initial: false,
            action: trace::Action {
                name: transition.action_name(explorer).into(),
                arguments: transition
                    .named_arguments(explorer)
                    .map(|(name, value)| Argument {
                        name: name.into(),
                        value: trace_value(explorer, value),
                    })
                    .collect(),
                source: Some((*transition.source).clone()),
            },
            branch,
            changes,
            mapped: None,
            fits: None,
        });
    }
    Trace {
        steps,
        end: None,
        stored: Default::default(),
    }
}
