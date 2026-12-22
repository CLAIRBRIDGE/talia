use super::*;

pub(super) fn replay<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
    report: &JobReport,
    trace: &Trace,
) -> Result<ReplayEnd, String> {
    replay_with_expression(
        explorer,
        job,
        report,
        trace,
        property_expression(explorer, job),
    )
}

pub(super) fn replay_with_expression<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
    report: &JobReport,
    trace: &Trace,
    property: Option<ExprId>,
) -> Result<ReplayEnd, String> {
    let end = expected_end(report);
    let inductive = report.actual == Actual::NotInductive;
    for (position, step) in trace.steps.iter().enumerate() {
        if step.index != position || step.initial != (position == 0) {
            return Err(format!("step {position} is out of order"));
        }
    }
    let mut states: Vec<State<'a>> = Vec::with_capacity(trace.steps.len());
    trace::replay_changes_with(trace, |position, values, written| {
        let state = match states.last() {
            Some(before) => read_written(explorer, position, values, written, before)?,
            None => read_state(explorer, position, values)?,
        };
        states.push(state);
        Ok::<(), String>(())
    })
    .map_err(|error| format!("the changes of the trace do not apply: {error}"))??;
    let Some(last) = states.len().checked_sub(1) else {
        return Err("the trace has no state".into());
    };
    let scenario = job.scenario.as_str();
    let failed = |what: String| move |error: RuntimeError| format!("{what}: {}", error.message);
    let mut environment = explorer
        .scenario_environment(scenario)
        .map_err(failed("the scenario cannot be read".into()))?;
    let named =
        |what: &str| property.ok_or_else(|| format!("{} is no {what} of the model", job.property));
    if inductive {
        let holds = explorer
            .eval_bool(named("invariant")?, Some(&states[0]), &mut environment)
            .map_err(failed(format!(
                "{} cannot be read at state 0",
                job.property
            )))?;
        if !holds {
            return Err(format!("state 0 breaks {}", job.property));
        }
    } else {
        let initial = explorer
            .initial_states(scenario)
            .map_err(failed("the initial states cannot be computed".into()))?;
        if !initial.contains(&states[0]) {
            return Err("state 0 is not an initial state".into());
        }
    }
    let mut stopped = excluded(explorer, job, &states[0], &mut environment)?;
    for position in 1..=last {
        let step = &trace.steps[position];
        let (before, after) = (&states[position - 1], &states[position]);
        if report.engine == "symbolic" && step.action.name == "stutter" && before == after {
            continue;
        }
        let label = step_label(step);
        if let Some(why) = &stopped {
            return Err(format!(
                "state {} {why}, so it has no step, but step {position} ({label}) leaves it",
                position - 1
            ));
        }
        let assertion_end = position == last && end == ReplayEnd::Assert;
        let transitions = explorer
            .successors(scenario, before)
            .map_err(failed(format!(
                "the steps of state {} cannot be computed",
                position - 1
            )))?;
        let exact = report.engine == "native";
        let found = transitions.iter().any(|transition| {
            transition.successor == *after
                && same_label(explorer, step, transition, exact)
                && match transition.assertion {
                    Some(assertion) => {
                        assertion_end && explorer.model.assertions[assertion].name == job.property
                    }
                    None => !assertion_end,
                }
        });
        if !found {
            let what = if assertion_end {
                format!(" that fails the assert {}", job.property)
            } else {
                String::new()
            };
            return Err(format!(
                "step {position} ({label}) is not a step of the model from state {}{what}",
                position - 1
            ));
        }
        let allowed = explorer
            .action_constraint_allows(&job.spec, before, after, &mut environment)
            .map_err(failed(format!(
                "the action constraints cannot be read at step {position}"
            )))?;
        stopped = if allowed {
            excluded(explorer, job, after, &mut environment)?
        } else {
            Some("is reached by a step that an action constraint excludes".into())
        };
    }
    let state = &states[last];
    let property_name = &job.property;
    let read = |error: RuntimeError| format!("the last state cannot be read: {}", error.message);
    match end {
        ReplayEnd::Deadlock => {
            if let Some(why) = stopped {
                return Err(format!("the last state {why}, so it is no deadlock"));
            }
            let steps = explorer.steps(scenario, state).map_err(failed(
                "the steps of the last state cannot be computed".into(),
            ))?;
            if !steps.is_empty() {
                return Err(format!("the last state has {} step(s)", steps.len()));
            }
        }
        ReplayEnd::Structural => {
            if explorer.structural(state, &mut environment).map_err(read)? {
                return Err("the last state is inside the declared types and ranges".into());
            }
        }
        ReplayEnd::Assert if last == 0 => {
            return Err(format!(
                "the trace has no step, so no assert {property_name} fails"
            ));
        }
        ReplayEnd::Assert => {}
        ReplayEnd::StepInvariant => {
            let Some(before) = last.checked_sub(1).map(|before| &states[before]) else {
                return Err(format!(
                    "the trace has no step, so it cannot break {property_name}"
                ));
            };
            if before == state && !job.names.is_mapped_assert_job(&job.property) {
                return Err(format!(
                    "the last step changes no state, so it cannot break {property_name}"
                ));
            }
            if explorer
                .eval_step_bool(named("step invariant")?, before, state, &mut environment)
                .map_err(read)?
            {
                return Err(format!("the last step does not break {property_name}"));
            }
        }
        ReplayEnd::Invariant => {
            if explorer
                .eval_bool(named("invariant")?, Some(state), &mut environment)
                .map_err(read)?
            {
                return Err(format!("the last state does not break {property_name}"));
            }
        }
        ReplayEnd::Reach => {
            if !explorer
                .eval_bool(named("reach property")?, Some(state), &mut environment)
                .map_err(read)?
            {
                return Err(format!("the last state does not reach {property_name}"));
            }
        }
        ReplayEnd::Temporal | ReplayEnd::Refinement => unreachable!("separate replay facts"),
    }
    Ok(end)
}

pub(super) fn property_expression(explorer: &Explorer<'_>, job: &Job) -> Option<ExprId> {
    let operator = job.checked_property();
    let index = explorer
        .model
        .symbols
        .iter()
        .position(|symbol| symbol.source_name == operator)?;
    match explorer.definitions[index]? {
        DefinitionKind::Value(expression) | DefinitionKind::Reach(expression) => Some(*expression),
        _ => None,
    }
}

pub(super) fn excluded<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
    state: &State<'a>,
    environment: &mut Environment<'a>,
) -> Result<Option<String>, String> {
    let failed = explorer
        .failed_constraints(&job.spec, state, environment)
        .map_err(|error| format!("a constraint cannot be read: {}", error.message))?;
    Ok(failed
        .first()
        .map(|name| format!("is excluded by constraint {name}")))
}

pub(super) fn read_state<'a>(
    explorer: &Explorer<'a>,
    position: usize,
    values: &BTreeMap<String, trace::Value>,
) -> Result<State<'a>, String> {
    let state = (0..explorer.model.states.len())
        .map(|index| read_value(explorer, position, index, values))
        .collect::<Result<Vec<_>, _>>()?;
    if let Some(name) = values.keys().find(|name| {
        !explorer
            .model
            .states
            .iter()
            .any(|symbol| explorer.model.symbol(*symbol).source_name == **name)
    }) {
        return Err(format!(
            "state {position} has a value of {name}, which is no state of the model"
        ));
    }
    Ok(State(state))
}

fn read_value<'a>(
    explorer: &Explorer<'a>,
    position: usize,
    index: usize,
    values: &BTreeMap<String, trace::Value>,
) -> Result<Value<'a>, String> {
    let symbol = explorer.model.symbol(explorer.model.states[index]);
    let name = &symbol.source_name;
    let value = values
        .get(name)
        .ok_or_else(|| format!("state {position} has no value of {name}"))?;
    symbol
        .ty
        .as_ref()
        .and_then(|ty| explorer.value_from_trace(value, ty))
        .filter(|read| {
            trace::normalized_value(&trace_value(explorer, read)) == trace::normalized_value(value)
        })
        .ok_or_else(|| {
            format!(
                "state {position} is no state of the model: {name} = {} is no value of its type",
                value.human()
            )
        })
}

pub(super) fn read_written<'a>(
    explorer: &Explorer<'a>,
    position: usize,
    values: &BTreeMap<String, trace::Value>,
    written: &BTreeSet<&str>,
    before: &State<'a>,
) -> Result<State<'a>, String> {
    let mut state = before.clone();
    for name in written {
        let index = explorer
            .model
            .states
            .iter()
            .position(|symbol| explorer.model.symbol(*symbol).source_name == *name)
            .ok_or_else(|| {
                format!("state {position} has a value of {name}, which is no state of the model")
            })?;
        state.0[index] = read_value(explorer, position, index, values)?;
    }
    Ok(state)
}

pub(super) fn step_label(step: &trace::Step) -> String {
    let action = &step.action;
    if action.name.is_empty() {
        return "action not known".into();
    }
    if action.arguments.is_empty() {
        return action.name.clone();
    }
    let arguments = action
        .arguments
        .iter()
        .map(|argument| argument.value.human())
        .collect::<Vec<_>>();
    format!("{}({})", action.name, arguments.join(", "))
}

pub(super) fn same_label<'a>(
    explorer: &Explorer<'a>,
    step: &trace::Step,
    transition: &Transition<'a>,
    exact: bool,
) -> bool {
    if step.action.name.is_empty() {
        return !exact;
    }
    if transition.action_name(explorer) != step.action.name {
        return !exact && transition.invokes_as(explorer, &step.action);
    }
    let arguments = transition
        .named_arguments(explorer)
        .map(|(name, value)| (name, trace::normalized_value(&trace_value(explorer, value))))
        .collect::<Vec<_>>();
    let mut reported = step.action.arguments.iter().map(|argument| {
        (
            argument.name.as_str(),
            trace::normalized_value(&argument.value),
        )
    });
    if exact {
        arguments.len() == step.action.arguments.len()
            && reported.zip(&arguments).all(|(left, right)| left == *right)
    } else {
        reported.all(|argument| arguments.contains(&argument))
    }
}
