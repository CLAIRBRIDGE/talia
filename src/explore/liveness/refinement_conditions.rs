use super::*;

pub(in crate::explore) fn refinement_fair_conditions<'a>(
    explorer: &Explorer<'a>,
    job: &crate::artifact::Job,
) -> Result<Vec<RefinementFairCondition<'a>>, RuntimeError> {
    let refinement = job.refinement.as_ref().expect("refinement metadata");
    let mut output = Vec::new();
    for fairness in &refinement.fairness {
        let action_symbol = explorer
            .model
            .symbols
            .iter()
            .position(|symbol| symbol.source_name == fairness.action)
            .map(SymbolId)
            .expect("mapped fairness action helper");
        let guard_symbol = explorer
            .model
            .symbols
            .iter()
            .position(|symbol| symbol.source_name == fairness.guard)
            .map(SymbolId)
            .expect("mapped fairness guard helper");
        let DefinitionKind::Function {
            parameters,
            body: action,
        } = explorer.definitions[action_symbol.0].expect("mapped fairness action definition")
        else {
            unreachable!("mapped fairness action is a function")
        };
        let DefinitionKind::Function {
            parameters: guard_parameters,
            body: guard,
        } = explorer.definitions[guard_symbol.0].expect("mapped fairness guard definition")
        else {
            unreachable!("mapped fairness guard is a function")
        };
        debug_assert_eq!(parameters.len(), guard_parameters.len());
        let indices = if let Some(domain_name) = &fairness.index_domain {
            let domain_symbol = explorer
                .model
                .symbols
                .iter()
                .position(|symbol| symbol.source_name == *domain_name)
                .map(SymbolId)
                .expect("mapped refinement index domain");
            let Some(DefinitionKind::Value(domain)) = explorer.definitions[domain_symbol.0] else {
                unreachable!("mapped refinement index domain is a value")
            };
            let mut environment = explorer.scenario_environment(&job.scenario)?;
            explorer
                .eval_set(*domain, None, &mut environment)?
                .into_iter()
                .map(Some)
                .collect::<Vec<_>>()
        } else {
            vec![None]
        };
        for index in indices {
            let mut arguments = index.iter().cloned().collect::<Vec<_>>();
            for argument_name in &fairness.arguments {
                let argument_symbol = explorer
                    .model
                    .symbols
                    .iter()
                    .position(|symbol| symbol.source_name == *argument_name)
                    .map(SymbolId)
                    .expect("mapped fairness argument");
                let Some(DefinitionKind::Value(argument)) = explorer.definitions[argument_symbol.0]
                else {
                    unreachable!("mapped fairness argument is a value")
                };
                let mut environment = explorer.scenario_environment(&job.scenario)?;
                let value = explorer.eval(*argument, None, &mut environment)?;
                arguments.push(if let Some(index) = &index {
                    let Value::Map(values) = value else {
                        unreachable!("indexed mapped fairness argument is a map")
                    };
                    values[index]
                } else {
                    value
                });
            }
            let argument_sets = if arguments.len() == parameters.len() {
                vec![arguments]
            } else {
                fair_values(
                    explorer,
                    job,
                    fairness,
                    index.as_ref(),
                    &arguments,
                    parameters.len(),
                )?
            };
            output.extend(
                argument_sets
                    .into_iter()
                    .map(|arguments| RefinementFairCondition {
                        strong: fairness.strong,
                        action: *action,
                        guard: *guard,
                        parameters: parameters.clone(),
                        guard_parameters: guard_parameters.clone(),
                        arguments,
                    }),
            );
        }
    }
    Ok(output)
}

fn fair_values<'a>(
    explorer: &Explorer<'a>,
    job: &crate::artifact::Job,
    fairness: &crate::artifact::JobRefinementFairness,
    index: Option<&Value<'a>>,
    prefix: &[Value<'a>],
    parameters: usize,
) -> Result<Vec<Vec<Value<'a>>>, RuntimeError> {
    let error = |why: &str| RuntimeError {
        stop: None,
        message: format!(
            "cannot find the parameter values of fair {}: {why}",
            job.names.display(&fairness.action)
        ),
        source: fairness.source.clone(),
    };
    let unavailable = "the abstract step does not show each instance of this action; write the \
                       instances as fair action(args)";
    let name = fairness.values.as_ref().ok_or_else(|| error(unavailable))?;
    let symbol = explorer
        .model
        .symbols
        .iter()
        .position(|symbol| symbol.source_name == *name)
        .ok_or_else(|| error(unavailable))?;
    let Some(DefinitionKind::Value(values)) = explorer.definitions[symbol] else {
        return Err(error(unavailable));
    };
    if explorer.model.expression(*values).effect.base > core::Level::Constant {
        return Err(error("a choose domain of the abstract step reads state"));
    }
    let mut environment = explorer.scenario_environment(&job.scenario)?;
    let mut value = explorer.eval(*values, None, &mut environment)?;
    if let Some(index) = index {
        let Value::Map(map) = value else {
            return Err(error("the values of an indexed instance are not a map"));
        };
        value = map[index];
    }
    let Value::Set(values) = value else {
        return Err(error("the values are not a set"));
    };
    let missing = parameters - prefix.len();
    values
        .into_iter()
        .map(|value| {
            let mut arguments = prefix.to_vec();
            if missing == 1 {
                arguments.push(value);
            } else {
                let Value::Tuple(parts) = value else {
                    return Err(error("the values are not tuples"));
                };
                if parts.len() != missing {
                    return Err(error("a tuple has the wrong size"));
                }
                arguments.extend(parts.iter().cloned());
            }
            Ok(arguments)
        })
        .collect()
}

pub(super) fn refinement_guard_enabled<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    state: usize,
    condition: &RefinementFairCondition<'a>,
) -> Result<bool, RuntimeError> {
    let state = super::graph_state(explorer, graph, state)
        .expect("stored native state can be reconstructed for refinement fairness");
    let mut environment = explorer.scenario_environment(&graph.scenario)?;
    for (parameter, argument) in condition.guard_parameters.iter().zip(&condition.arguments) {
        environment[parameter.0] = Some(*argument);
    }
    explorer.eval_bool(condition.guard, Some(&state), &mut environment)
}

pub(super) fn refinement_edge_matches<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    source: usize,
    edge: u32,
    condition: &RefinementFairCondition<'a>,
) -> Result<bool, RuntimeError> {
    let before = super::graph_state(explorer, graph, source)
        .expect("stored native state can be reconstructed for refinement fairness");
    let edge = graph.edge(edge);
    let after = match &edge.concrete_successor {
        Some(successor) => successor.decode_in(explorer),
        None => super::graph_state(explorer, graph, edge.target as usize)
            .expect("stored native state can be reconstructed for refinement fairness"),
    };
    let mut environment = explorer.scenario_environment(&graph.scenario)?;
    for (parameter, argument) in condition.parameters.iter().zip(&condition.arguments) {
        environment[parameter.0] = Some(*argument);
    }
    explorer.eval_step_bool(condition.action, &before, &after, &mut environment)
}
