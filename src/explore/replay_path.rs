use super::*;
use replay_facts::{excluded, read_state, read_written, same_label, step_label};

pub(super) enum Failure<F = String> {
    Fact(F),
    Unchecked(String),
}

impl Failure {
    pub(super) fn unread(what: &str, error: RuntimeError) -> Self {
        Self::Unchecked(format!("{what}: {}", error.message))
    }
}

pub(super) struct Path<'a> {
    pub states: Vec<State<'a>>,
    pub outgoing: Vec<Option<Vec<Transition<'a>>>>,
    pub stopped: Vec<bool>,
    pub taken: Vec<Vec<ActionInstance<'a>>>,
    pub stuttering: Vec<bool>,
    pub jumps: Vec<bool>,
}

pub(super) fn read<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
    report: &JobReport,
    trace: &Trace,
) -> Result<Path<'a>, Failure> {
    let mut states: Vec<State<'a>> = Vec::with_capacity(trace.steps.len());
    trace::replay_changes_with(trace, |position, values, written| {
        let state = match states.last() {
            Some(before) => read_written(explorer, position, values, written, before)?,
            None => read_state(explorer, position, values)?,
        };
        states.push(state);
        Ok::<(), String>(())
    })
    .map_err(|error| Failure::Fact(format!("the changes of the trace do not apply: {error}")))?
    .map_err(|reason| {
        if report.engine == "native" {
            Failure::Fact(reason)
        } else {
            Failure::Unchecked(reason)
        }
    })?;
    if states.is_empty() {
        return Err(Failure::Unchecked("the trace has no state".into()));
    }
    let initial = explorer
        .initial_states(&job.scenario)
        .map_err(|error| Failure::unread("the initial states cannot be computed", error))?;
    if !initial.contains(&states[0]) {
        return Err(Failure::Fact("state 0 is not an initial state".into()));
    }
    let mut path = Path {
        outgoing: vec![None; states.len()],
        stopped: vec![false; states.len()],
        taken: vec![vec![]; states.len()],
        stuttering: vec![false; states.len()],
        states,
        jumps: vec![false; trace.steps.len()],
    };
    let mut environment = explorer
        .scenario_environment(&job.scenario)
        .map_err(|error| Failure::Unchecked(error.message))?;
    let mut stopped =
        excluded(explorer, job, &path.states[0], &mut environment).map_err(Failure::Unchecked)?;
    path.stopped[0] = stopped.is_some();
    for position in 1..path.states.len() {
        let step = &trace.steps[position];
        let before = &path.states[position - 1];
        let after = &path.states[position];
        if (trace.end.is_some() || report.engine == "symbolic") && step.action.name == "stutter" {
            if before != after {
                return Err(Failure::Fact(format!(
                    "step {position} stutters between unequal states"
                )));
            }
            path.stopped[position] = stopped.is_some();
            path.stuttering[position] = true;
            continue;
        }
        if let Some(why) = &stopped {
            return Err(Failure::Fact(format!(
                "state {} {why}, so it has no step, but step {position} ({}) leaves it",
                position - 1,
                step_label(step)
            )));
        }
        if step.action.name.starts_with("kept by view ") {
            let same = explorer
                .same_view(&job.spec, &job.scenario, before, after)
                .map_err(|error| Failure::unread("the view cannot be read", error))?;
            if !same {
                return Err(Failure::Fact(format!(
                    "step {position} ({}) goes between states with different view values",
                    step_label(step)
                )));
            }
            path.jumps[position] = true;
            stopped = excluded(explorer, job, &path.states[position], &mut environment)
                .map_err(Failure::Unchecked)?;
            path.stopped[position] = stopped.is_some();
            continue;
        }
        let after = after.clone();
        let transitions = path.successors(explorer, job, position - 1)?;
        let matching: Vec<_> = transitions
            .iter()
            .filter(|transition| {
                transition.successor == after
                    && transition.assertion.is_none()
                    && same_label(explorer, step, transition, report.engine == "native")
                    && branch_matches(explorer, step, transition, report.engine == "native")
            })
            .collect();
        if matching.is_empty() {
            return Err(Failure::Fact(format!(
                "step {position} ({}) is not a step of the model with its arguments and branch from state {}",
                step_label(step),
                position - 1
            )));
        }
        let taken = labels(&matching);
        path.taken[position] = taken;
        let (before, after) = (&path.states[position - 1], &path.states[position]);
        let allowed = explorer
            .action_constraint_allows(&job.spec, before, after, &mut environment)
            .map_err(|error| Failure::unread("an action constraint cannot be read", error))?;
        stopped = if allowed {
            excluded(explorer, job, after, &mut environment).map_err(Failure::Unchecked)?
        } else {
            Some("is reached by a step that an action constraint excludes".into())
        };
        path.stopped[position] = stopped.is_some();
    }
    Ok(path)
}

impl<'a> Path<'a> {
    pub(super) fn successors(
        &mut self,
        explorer: &Explorer<'a>,
        job: &Job,
        position: usize,
    ) -> Result<&[Transition<'a>], Failure> {
        if self.stopped[position] {
            self.outgoing[position].get_or_insert_with(Vec::new);
            return Ok(self.outgoing[position].as_deref().unwrap());
        }
        if self.outgoing[position].is_none() {
            self.outgoing[position] = Some(
                explorer
                    .successors(&job.scenario, &self.states[position])
                    .map_err(|error| {
                        Failure::Unchecked(format!(
                            "the steps of state {position} cannot be computed: {}",
                            error.message
                        ))
                    })?,
            );
        }
        Ok(self.outgoing[position].as_deref().unwrap())
    }
}

fn branch_matches(
    explorer: &Explorer<'_>,
    step: &Step,
    transition: &Transition<'_>,
    exact: bool,
) -> bool {
    if !exact && step.branch.is_none() {
        return true;
    }
    let mut changes = vec![];
    let branch = annotate_changes(explorer.checked, &transition.edge, &mut changes);
    branch == step.branch
}

pub(super) fn labels<'a>(transitions: &[&Transition<'a>]) -> Vec<ActionInstance<'a>> {
    let mut labels = vec![];
    for transition in transitions {
        for instance in transition.instances.iter() {
            if !labels.contains(instance) {
                labels.push(instance.clone());
            }
        }
    }
    labels
}
