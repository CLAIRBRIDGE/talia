use super::*;
use crate::trace::TraceEnd;
use replay_path::{Failure, Path};

pub(super) enum Fault {
    Invalid(String),
    FairnessBlocksFiniteStutter,
}

impl From<Failure> for Failure<Fault> {
    fn from(failure: Failure) -> Self {
        match failure {
            Failure::Fact(fact) => Self::Fact(Fault::Invalid(fact)),
            Failure::Unchecked(reason) => Self::Unchecked(reason),
        }
    }
}

pub(super) fn replay<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
    report: &JobReport,
    trace: &Trace,
    named_invariant: bool,
) -> Result<ReplayMark, Fault> {
    let mut mark = mark(report, trace);
    if let Err(failure) = shape(job, trace) {
        match failure {
            Failure::Fact(fact) => return Err(Fault::Invalid(fact)),
            Failure::Unchecked(reason) => partial(&mut mark, reason),
        }
        return Ok(mark);
    }
    if report.engine == "tlc" && job.view.is_some() {
        partial(
            &mut mark,
            "the trace is under a view; printed states need not be connected by model steps".into(),
        );
        return Ok(mark);
    }
    match check(explorer, job, report, trace, named_invariant, &mut mark) {
        Ok(()) => {}
        Err(Failure::Unchecked(reason)) => partial(&mut mark, reason),
        Err(Failure::Fact(fact)) => return Err(fact),
    }
    Ok(mark)
}

fn mark(report: &JobReport, trace: &Trace) -> ReplayMark {
    ReplayMark {
        checked: true,
        steps: trace.steps.len().saturating_sub(1),
        fault: None,
        end: expected_end(report),
        inductive: false,
        path: Some(false),
        property: None,
        fairness: Some(false),
        not_checked: None,
        loop_step: trace.end.as_ref().map(|end| match end {
            TraceEnd::Loop { step } | TraceEnd::Stuttering { step } => *step,
        }),
    }
}

pub(super) fn unchecked(report: &JobReport, trace: &Trace, reason: String) -> ReplayMark {
    let mut mark = mark(report, trace);
    partial(&mut mark, reason);
    mark
}

fn check<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
    report: &JobReport,
    trace: &Trace,
    named_invariant: bool,
    mark: &mut ReplayMark,
) -> Result<(), Failure<Fault>> {
    let mut path = replay_path::read(explorer, job, report, trace)?;
    mark.path = Some(true);
    mark.steps = path.states.len() - 1;
    let jumped = path.jumps.iter().any(|jump| *jump);
    if jumped && trace.end.is_none() {
        partial(
            mark,
            "a finite trace under a view has a kept-by-view step; the check of its last step is not made"
                .into(),
        );
        return Ok(());
    }
    let mut closed_loop = None;
    if let Some(end) = &trace.end {
        let (start, count, closing) = close(explorer, job, report, &mut path, end)?;
        closed_loop = Some((start, count));
        if jumped && job.kind == "refinement_fairness" {
            partial(
                mark,
                "the abstract refinement fairness condition across a kept-by-view step".into(),
            );
            return Ok(());
        }
        if !(jumped && has_fairness(explorer, &job.spec)) {
            if let Some(fact) =
                replay_fairness::first_violation(explorer, job, &mut path, start, count, &closing)?
            {
                let fact = if matches!(end, TraceEnd::Stuttering { .. }) {
                    format!("the stuttering end has an enabled fair instance: {fact}")
                } else {
                    fact
                };
                return Err(Failure::Fact(Fault::Invalid(fact)));
            }
            mark.fairness = Some(true);
        }
    }
    if job.kind == "refinement_fairness" {
        let Some((start, count)) = closed_loop else {
            partial(mark, "the refinement fairness trace has no loop".into());
            return Ok(());
        };
        refinement::check(explorer, job, &path, start, count)?;
        mark.property = Some(true);
        return Ok(());
    }
    if jumped && job.kind == "refinement" {
        partial(
            mark,
            "a refinement trace under a view has a kept-by-view step; its last step is not judged"
                .into(),
        );
        return Ok(());
    }
    if job.kind == "refinement" {
        refinement_end(explorer, job, &path.states)?;
        mark.property = Some(true);
        return Ok(());
    }
    let expression = replay_facts::property_expression(explorer, job).ok_or_else(|| {
        Failure::<Fault>::Unchecked(format!(
            "{} is no temporal property of the model",
            job.property
        ))
    })?;
    let stuttering = !has_fairness(explorer, &job.spec);
    let last_closure = TraceEnd::Stuttering { step: 0 };
    let last = path.states.len() - 1;
    let whole_closure = TraceEnd::Stuttering { step: last };
    if trace.end.is_none()
        && path.states.len() > 1
        && liveness::lasso_falsifies(
            explorer,
            &job.scenario,
            expression,
            &[],
            &path.states[last..],
            stuttering.then_some(&last_closure),
        ) == Some(false)
    {
        return Err(Failure::Fact(Fault::Invalid(format!(
            "the last state does not break an always body of {}",
            job.property
        ))));
    }
    let end = trace
        .end
        .as_ref()
        .or_else(|| stuttering.then_some(&whole_closure));
    match falsifies(explorer, job, expression, &path, end) {
        Some(true) => mark.property = Some(true),
        Some(false) => {
            if end.is_none()
                && report.engine == "tlc"
                && named_invariant
                && false_folded_constant_eventually(explorer, job)
                && falsifies(explorer, job, expression, &path, Some(&whole_closure)) == Some(true)
                && matches!(
                    replay_fairness::first_violation(explorer, job, &mut path, last, last + 1, &[]),
                    Ok(Some(_))
                )
            {
                return Err(Failure::Fact(Fault::FairnessBlocksFiniteStutter));
            }
            return Err(Failure::Fact(Fault::Invalid(format!(
                "the run does not break {}",
                job.property
            ))));
        }
        None => partial(
            mark,
            "the temporal property is outside the evaluator's fragment or an atom cannot be read"
                .into(),
        ),
    }
    if jumped && has_fairness(explorer, &job.spec) && mark.not_checked.is_none() {
        partial(
            mark,
            "the fairness of the spec across a kept-by-view step".into(),
        );
    }
    Ok(())
}

fn falsifies<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
    expression: ExprId,
    path: &Path<'a>,
    end: Option<&TraceEnd>,
) -> Option<bool> {
    let read = |states: &[State<'a>], end: Option<&TraceEnd>| {
        liveness::lasso_falsifies(explorer, &job.scenario, expression, &[], states, end)
    };
    if !path.jumps.iter().any(|jump| *jump) {
        return read(&path.states, end);
    }
    let printed = read(&path.states, end);
    let mut merged = [true, false]
        .map(|keep_before| {
            let leaves: Vec<bool> = (0..path.states.len())
                .map(|position| {
                    if keep_before {
                        path.jumps[position]
                    } else {
                        path.jumps.get(position + 1).copied().unwrap_or(false)
                    }
                })
                .collect();
            let place = |position: usize| {
                let mut position = position;
                while leaves[position] {
                    if keep_before {
                        position -= 1;
                    } else {
                        position += 1;
                    }
                }
                leaves[..position].iter().filter(|leaves| !**leaves).count()
            };
            let states: Vec<State<'a>> = path
                .states
                .iter()
                .zip(&leaves)
                .filter(|(_, leaves)| !**leaves)
                .map(|(state, _)| state.clone())
                .collect();
            let end = end.map(|end| match end {
                TraceEnd::Loop { step } => TraceEnd::Loop { step: place(*step) },
                TraceEnd::Stuttering { step } => TraceEnd::Stuttering { step: place(*step) },
            });
            read(&states, end.as_ref())
        })
        .into_iter();
    let (before, after) = (merged.next().unwrap(), merged.next().unwrap());
    (before == printed && after == printed)
        .then_some(printed)
        .flatten()
}

pub(super) fn has_fairness(explorer: &Explorer<'_>, spec: &str) -> bool {
    explorer.model.definitions.iter().any(|definition| {
        explorer.model.symbol(definition.symbol).source_name == spec
            && matches!(&definition.kind, DefinitionKind::Spec { fairness, .. } if !fairness.is_empty())
    })
}

fn shape(job: &Job, trace: &Trace) -> Result<(), Failure> {
    for (position, step) in trace.steps.iter().enumerate() {
        if step.index != position || step.initial != (position == 0) {
            return Err(Failure::Fact(format!("step {position} is out of order")));
        }
        if job.view.is_none() && step.action.name.starts_with("kept by view ") {
            return Err(Failure::Fact(
                "a kept-by-view step has no view in this job".into(),
            ));
        }
        if position == 0 && step.action.name.starts_with("kept by view ") {
            return Err(Failure::Fact(
                "the first state is a kept-by-view step".into(),
            ));
        }
    }
    let Some(last) = trace.steps.len().checked_sub(1) else {
        return Err(Failure::Unchecked("the trace has no state".into()));
    };
    match trace.end.as_ref() {
        Some(TraceEnd::Loop { step }) if *step > last => Err(Failure::Unchecked(format!(
            "loop step {step} is outside the trace"
        ))),
        Some(TraceEnd::Stuttering { step }) if *step != last => Err(Failure::Fact(
            "the stuttering end is not at the last state".into(),
        )),
        _ => Ok(()),
    }
}

fn partial(mark: &mut ReplayMark, reason: String) {
    mark.checked = false;
    mark.not_checked = Some(reason);
}

fn close<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
    report: &JobReport,
    path: &mut Path<'a>,
    end: &TraceEnd,
) -> Result<(usize, usize, Vec<ActionInstance<'a>>), Failure> {
    let last = path.states.len() - 1;
    let start = match end {
        TraceEnd::Loop { step } | TraceEnd::Stuttering { step } => *step,
    };
    if path.stopped[start..=last].iter().any(|stopped| *stopped) {
        let fact = if matches!(end, TraceEnd::Stuttering { .. }) {
            "the stuttering end is at a stopped state"
        } else {
            "the loop closes on a stopped state"
        };
        return Err(Failure::Fact(fact.into()));
    }
    if matches!(end, TraceEnd::Stuttering { .. }) {
        stutter_end(explorer, job, report, path, last)?;
        return Ok((start, last + 1, vec![]));
    }
    if start < last && path.states[start] == path.states[last] {
        if path.stuttering[start + 1..=last]
            .iter()
            .all(|stutter| *stutter)
        {
            stutter_end(explorer, job, report, path, last)?;
        }
        return Ok((start, last, path.taken[last].clone()));
    }
    if report.engine != "tlc" {
        return Err(Failure::Fact(format!(
            "the loop does not close at step {start}"
        )));
    }
    let target = path.states[start].clone();
    let before = path.states[last].clone();
    let mut environment = explorer
        .scenario_environment(&job.scenario)
        .map_err(|error| Failure::Unchecked(error.message))?;
    if !explorer
        .action_constraint_allows(&job.spec, &before, &target, &mut environment)
        .map_err(|error| Failure::Unchecked(error.message))?
    {
        return Err(Failure::Fact(
            "the closing step is excluded by an action constraint".into(),
        ));
    }
    let matching: Vec<_> = path
        .successors(explorer, job, last)?
        .iter()
        .filter(|transition| transition.successor == target && transition.assertion.is_none())
        .collect();
    if matching.is_empty() {
        return Err(Failure::Fact(format!(
            "no model step closes the loop at step {start}"
        )));
    }
    Ok((start, last + 1, replay_path::labels(&matching)))
}

fn stutter_end<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
    report: &JobReport,
    path: &mut Path<'a>,
    last: usize,
) -> Result<(), Failure> {
    if transitions::has_step(path.successors(explorer, job, last)?)
        || graph_read::allows_deadlock(explorer.checked, &job.spec)
    {
        return Ok(());
    }
    if matches!(report.engine.as_str(), "symbolic" | "apalache") {
        Err(Failure::Unchecked(
            "the engine does not check deadlock; the stuttering end at a state with no step is not judged".into(),
        ))
    } else {
        Err(Failure::Fact(
            "the stuttering end has no step without allow Deadlock".into(),
        ))
    }
}

fn refinement_end<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
    states: &[State<'a>],
) -> Result<(), Failure> {
    let refinement = job
        .refinement
        .as_ref()
        .ok_or_else(|| Failure::Unchecked("the refinement metadata is missing".into()))?;
    let name = if states.len() == 1 {
        &refinement.init
    } else {
        &refinement.step
    };
    let expression = explorer
        .model
        .symbols
        .iter()
        .position(|symbol| symbol.source_name == *name)
        .and_then(|index| match explorer.definitions[index] {
            Some(DefinitionKind::Value(expression)) => Some(*expression),
            _ => None,
        })
        .ok_or_else(|| Failure::Unchecked(format!("{name} is no mapped refinement predicate")))?;
    let mut environment = explorer
        .scenario_environment(&job.scenario)
        .map_err(|error| Failure::Unchecked(error.message))?;
    let holds = if states.len() == 1 {
        explorer.eval_bool(expression, Some(&states[0]), &mut environment)
    } else {
        let last = states.len() - 1;
        explorer.eval_step_bool(
            expression,
            &states[last - 1],
            &states[last],
            &mut environment,
        )
    }
    .map_err(|error| Failure::unread("the mapped refinement cannot be read", error))?;
    if holds {
        let fact = if states.len() == 1 {
            "the initial mapping is an abstract initial state"
        } else {
            "the last step is a mapped abstract step"
        };
        return Err(Failure::Fact(fact.into()));
    }
    Ok(())
}

#[path = "temporal_replay_refinement.rs"]
mod refinement;

#[cfg(test)]
#[path = "temporal_replay_tests.rs"]
mod tests;
