use super::*;
use replay_path::Failure;

pub(super) struct Enabled<'a> {
    pub instance: ActionInstance<'a>,
    pub targets: Vec<State<'a>>,
}

pub(super) fn enabled<'a>(
    explorer: &Explorer<'a>,
    clause: &core::Fairness,
    before: &State<'a>,
    successors: &[Transition<'a>],
    environment: &mut Environment<'a>,
) -> Result<Vec<Enabled<'a>>, Failure> {
    let mut enabled = vec![];
    visit(
        explorer,
        clause,
        before,
        successors,
        environment,
        0,
        &mut enabled,
    )?;
    Ok(enabled)
}

#[allow(clippy::too_many_arguments)]
fn visit<'a>(
    explorer: &Explorer<'a>,
    clause: &core::Fairness,
    before: &State<'a>,
    successors: &[Transition<'a>],
    environment: &mut Environment<'a>,
    bound: usize,
    output: &mut Vec<Enabled<'a>>,
) -> Result<(), Failure> {
    if let Some((symbol, domain)) = clause.bounds.get(bound) {
        let values = explorer
            .eval_set(*domain, None, environment)
            .map_err(|error| Failure::unread("a fairness scope cannot be read", error))?;
        let saved = environment[symbol.0];
        for value in values {
            environment[symbol.0] = Some(value);
            visit(
                explorer,
                clause,
                before,
                successors,
                environment,
                bound + 1,
                output,
            )?;
        }
        environment[symbol.0] = saved;
        return Ok(());
    }
    let arguments = clause
        .arguments
        .iter()
        .map(|expression| explorer.eval(*expression, None, environment))
        .collect::<Result<Vec<_>, _>>()
        .map_err(|error| Failure::unread("fairness arguments cannot be read", error))?;
    let instance = ActionInstance {
        symbol: clause.target,
        arguments,
    };
    let Some(DefinitionKind::Action { parameters, body }) = explorer.definitions[clause.target.0]
    else {
        return Err(Failure::Unchecked(
            "a fair name is no action of the model".into(),
        ));
    };
    let mark = environment.mark();
    for (parameter, value) in parameters.iter().zip(&instance.arguments) {
        environment.bind(parameter.0, Some(*value));
    }
    let relation = explorer.action(
        *body,
        before,
        environment,
        Some(Leaf {
            symbol: clause.target,
            site_symbol: clause.target,
            arguments: instance.arguments.clone(),
            bindings: vec![],
            instances: vec![instance.clone()],
        }),
        None,
        None,
    );
    environment.truncate(mark);
    let mut targets = vec![];
    let relation =
        relation.map_err(|error| Failure::unread("a fair relation cannot be read", error))?;
    if successors.iter().any(|step| {
        step.assertion.is_none()
            && step.instances.contains(&instance)
            && changes(explorer, clause, before, &step.successor)
            && !relation
                .iter()
                .any(|fair| fair.assertion.is_none() && fair.successor == step.successor)
    }) {
        let name = &explorer.model.symbol(clause.target).source_name;
        return Err(Failure::Unchecked(format!(
            "fairness of {name} is judged on edge labels by the native search; the replay does not rebuild them"
        )));
    }
    for transition in relation {
        let after = transition.successor;
        if transition.assertion.is_none()
            && changes(explorer, clause, before, &after)
            && successors
                .iter()
                .any(|step| step.assertion.is_none() && step.successor == after)
            && !targets.contains(&after)
        {
            targets.push(after);
        }
    }
    if !targets.is_empty() {
        if let Some(existing) = output.iter_mut().find(|entry| entry.instance == instance) {
            existing.targets.extend(targets);
        } else {
            output.push(Enabled { instance, targets });
        }
    }
    Ok(())
}

pub(super) fn changes(
    explorer: &Explorer<'_>,
    clause: &core::Fairness,
    before: &State<'_>,
    after: &State<'_>,
) -> bool {
    if clause.variables.is_empty() {
        before != after
    } else {
        clause.variables.iter().any(|variable| {
            let index = explorer
                .model
                .states
                .iter()
                .position(|state| state == variable);
            index.is_some_and(|index| before.0[index] != after.0[index])
        })
    }
}
