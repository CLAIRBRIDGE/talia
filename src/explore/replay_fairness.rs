use super::*;
use replay_path::{Failure, Path};

pub(super) fn first_violation<'a>(
    explorer: &Explorer<'a>,
    job: &Job,
    path: &mut Path<'a>,
    start: usize,
    end: usize,
    closing: &[ActionInstance<'a>],
) -> Result<Option<String>, Failure> {
    let clauses = spec_fairness(explorer, &job.spec);
    let mut environment = explorer
        .scenario_environment(&job.scenario)
        .map_err(|error| Failure::Unchecked(error.message))?;
    for position in start..end {
        path.successors(explorer, job, position)?;
    }
    for clause in clauses {
        let mut instances = vec![];
        let mut enabled = vec![];
        let mut taken = vec![];
        for position in start..end {
            if path.stopped[position] {
                enabled.push(vec![]);
                continue;
            }
            let source = &path.states[position];
            let after = if position + 1 < end {
                &path.states[position + 1]
            } else {
                &path.states[start]
            };
            let relations = replay_fair_steps::enabled(
                explorer,
                clause,
                source,
                path.outgoing[position].as_ref().unwrap(),
                &mut environment,
            )?;
            let mut here = vec![];
            for relation in relations {
                let instance = relation.instance;
                if !instances.contains(&instance) {
                    instances.push(instance.clone());
                }
                let labels: &[ActionInstance<'a>] = if position + 1 < end {
                    &path.taken[position + 1]
                } else {
                    closing
                };
                if replay_fair_steps::changes(explorer, clause, source, after)
                    && (labels.contains(&instance) || relation.targets.contains(after))
                    && !taken.contains(&instance)
                {
                    taken.push(instance.clone());
                }
                here.push(instance);
            }
            enabled.push(here);
        }
        for instance in instances {
            let required = if clause.strong {
                enabled.iter().any(|at| at.contains(&instance))
            } else {
                enabled.iter().all(|at| at.contains(&instance))
            };
            if required && !taken.contains(&instance) {
                let strength = if clause.strong { "strong" } else { "weak" };
                let name = explorer.model.symbol(instance.symbol).source_name.as_str();
                let arguments = instance
                    .arguments
                    .iter()
                    .map(|value| trace_value(explorer, value).human())
                    .collect::<Vec<_>>();
                let call = if arguments.is_empty() {
                    name.to_string()
                } else {
                    format!("{name}({})", arguments.join(", "))
                };
                return Ok(Some(format!(
                    "the loop breaks {strength} fairness of {call}: enabled but never taken"
                )));
            }
        }
    }
    Ok(None)
}

fn spec_fairness<'e>(explorer: &'e Explorer<'_>, spec: &str) -> &'e [core::Fairness] {
    explorer
        .model
        .definitions
        .iter()
        .find_map(|definition| {
            if explorer.model.symbol(definition.symbol).source_name != spec {
                return None;
            }
            match &definition.kind {
                DefinitionKind::Spec { fairness, .. } => Some(fairness.as_slice()),
                _ => None,
            }
        })
        .unwrap_or(&[])
}
