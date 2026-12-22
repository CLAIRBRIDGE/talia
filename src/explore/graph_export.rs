use super::*;

pub fn state_graph(
    model: &core::Model,
    checked: &Checked,
    scenario: &str,
    properties: &[Job],
    max_states: usize,
) -> Result<StateGraph, String> {
    thread::scope(|scope| {
        trace::spawn_native(scope, "talia-native-evaluation", move || {
            state_graph_on_evaluation_stack(model, checked, scenario, properties, max_states)
        })
        .map_or_else(
            || Err(trace::native_stop_error()),
            |handle| handle.join().expect("native evaluation thread panicked"),
        )
    })
}

pub(super) fn state_graph_on_evaluation_stack(
    model: &core::Model,
    checked: &Checked,
    scenario: &str,
    properties: &[Job],
    max_states: usize,
) -> Result<StateGraph, String> {
    let arena = crate::explore::ValueArena::default();
    let explorer = Explorer::new(model, checked, &arena);
    let mut highlighted: Vec<(String, String)> = vec![];
    let mut expressions = vec![];
    let mut step_expressions = vec![];
    let mut structural = false;
    for job in properties {
        if job.scenario != scenario
            || !matches!(job.kind.as_str(), "invariant" | "reach")
            || highlighted.iter().any(|(name, _)| *name == job.property)
        {
            continue;
        }
        if job.property == "<structural>" {
            structural = true;
        } else if let Some(DefinitionKind::Value(expression) | DefinitionKind::Reach(expression)) =
            explorer
                .model
                .symbols
                .iter()
                .position(|symbol| symbol.source_name == job.checked_property())
                .and_then(|index| explorer.definitions[index])
        {
            if job.step {
                step_expressions.push((job.property.clone(), *expression));
            } else {
                expressions.push((job.property.clone(), job.kind.clone(), *expression));
            }
        } else {
            continue;
        }
        highlighted.push((job.property.clone(), job.kind.clone()));
    }
    let mut environment = explorer
        .scenario_environment(scenario)
        .map_err(|error| error.to_string())?;
    let mut initial = explorer
        .initial_states(scenario)
        .map_err(|error| error.to_string())?;
    initial.sort();
    initial.dedup();
    let mut ids: HashMap<State<'_>, usize> = HashMap::default();
    let mut states: Vec<State<'_>> = vec![];
    for state in &initial {
        ids.insert(state.clone(), states.len());
        states.push(state.clone());
    }
    let initial_ids = (0..states.len()).collect::<Vec<_>>();
    let too_many = |reached: usize| {
        format!(
            "state graph exceeds --max-states {max_states}: at least {reached} states are reachable in {scenario}; raise --max-states or pick a smaller scenario"
        )
    };
    if states.len() > max_states {
        return Err(too_many(states.len()));
    }
    let mut nodes = vec![];
    let mut transitions = BTreeSet::new();
    let mut next = 0;
    while next < states.len() {
        let state = states[next].clone();
        let mut marks = vec![];
        if structural
            && !explorer
                .structural(&state, &mut environment)
                .map_err(|error| error.to_string())?
        {
            marks.push("<structural>".to_string());
        }
        for (name, kind, expression) in &expressions {
            let value = explorer
                .eval_bool(*expression, Some(&state), &mut environment)
                .map_err(|error| error.to_string())?;
            if (kind == "reach" && value) || (kind == "invariant" && !value) {
                marks.push(name.clone());
            }
        }
        let successors = explorer
            .steps(scenario, &state)
            .map_err(|error| error.to_string())?;
        nodes.push(GraphNode {
            values: explorer
                .state_values(&state)
                .into_iter()
                .map(|(name, value)| (name, value.human()))
                .collect(),
            marks,
            deadlock: successors.is_empty(),
        });
        for transition in successors {
            let target = match ids.get(&transition.successor) {
                Some(target) => *target,
                None => {
                    if states.len() >= max_states {
                        return Err(too_many(states.len() + 1));
                    }
                    ids.insert(transition.successor.clone(), states.len());
                    states.push(transition.successor.clone());
                    states.len() - 1
                }
            };
            let mut edge_marks = Vec::new();
            if transition.successor != state {
                for (name, expression) in &step_expressions {
                    if !explorer
                        .eval_step_bool(
                            *expression,
                            &state,
                            &transition.successor,
                            &mut environment,
                        )
                        .map_err(|error| error.to_string())?
                    {
                        edge_marks.push(name.clone());
                    }
                }
            }
            transitions.insert((
                next,
                target,
                transition.action_name(&explorer).into(),
                transition
                    .named_arguments(&explorer)
                    .map(|(name, value)| (name.to_owned(), trace_value(&explorer, value).human()))
                    .collect::<Vec<_>>(),
                edge_marks,
            ));
        }
        next += 1;
    }
    Ok(StateGraph {
        scenario: scenario.to_string(),
        initial: initial_ids,
        nodes,
        transitions: transitions
            .into_iter()
            .map(|(from, to, action, arguments, marks)| GraphTransition {
                from,
                to,
                action,
                arguments,
                marks,
            })
            .collect(),
        properties: highlighted,
    })
}

pub(super) fn outcome_name(outcome: &Outcome) -> &'static str {
    match outcome {
        Outcome::Holds => "Holds",
        Outcome::Counterexample => "Counterexample",
        Outcome::Witness => "Witness",
        Outcome::Unreachable => "Unreachable",
        Outcome::Deadlock => "Deadlock",
    }
}
