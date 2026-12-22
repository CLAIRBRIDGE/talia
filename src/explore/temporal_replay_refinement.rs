use super::*;
use replay_path::{Failure, Path};

pub(super) fn check<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
    path: &Path<'a>,
    start: usize,
    count: usize,
) -> Result<(), Failure> {
    if job.refinement.is_none() {
        return Err(Failure::Unchecked(
            "the refinement metadata is missing".into(),
        ));
    }
    let conditions = liveness::refinement_fair_conditions(explorer, job)
        .map_err(|error| Failure::unread("the abstract fair conditions cannot be read", error))?;
    if conditions.is_empty() {
        return Err(Failure::Unchecked(
            "the job has no abstract fair condition".into(),
        ));
    }
    for condition in &conditions {
        let mut enabled = vec![];
        let mut taken = false;
        for position in start..count {
            let before = &path.states[position];
            let after = if position + 1 < count {
                &path.states[position + 1]
            } else {
                &path.states[start]
            };
            let mut environment = explorer
                .scenario_environment(&job.scenario)
                .map_err(|error| Failure::Unchecked(error.message))?;
            for (parameter, argument) in condition.guard_parameters.iter().zip(&condition.arguments)
            {
                environment[parameter.0] = Some(*argument);
            }
            enabled.push(
                explorer
                    .eval_bool(condition.guard, Some(before), &mut environment)
                    .map_err(|error| Failure::unread("an abstract guard cannot be read", error))?,
            );
            for (parameter, argument) in condition.parameters.iter().zip(&condition.arguments) {
                environment[parameter.0] = Some(*argument);
            }
            taken |= explorer
                .eval_step_bool(condition.action, before, after, &mut environment)
                .map_err(|error| Failure::unread("an abstract step cannot be read", error))?;
        }
        let required = if condition.strong {
            enabled.iter().any(|enabled| *enabled)
        } else {
            enabled.iter().all(|enabled| *enabled)
        };
        if required && !taken {
            return Ok(());
        }
    }
    Err(Failure::Fact(
        "the loop keeps every abstract fair condition: no instance is enabled and never taken"
            .into(),
    ))
}
