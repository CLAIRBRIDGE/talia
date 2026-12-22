use super::*;

pub(super) fn action<'a>(
    builder: &mut Builder<'_, 'a>,
    symbol: SymbolId,
    arguments: &[ExprId],
    parameters: Vec<SymbolId>,
    body: ActionId,
    source: Span,
) -> Thunk<'a, Value<'a>> {
    let arguments: Vec<_> = arguments.iter().map(|&id| builder.node(id)).collect();
    guarded(
        move |e, state, environment, cache| {
            let values = arguments
                .iter()
                .map(|node| node.eval(e, state, environment, cache))
                .collect::<Result<Arguments<'a>, _>>()?;
            let before = state.expect("action predicate has a before-state");
            let after = State(
                e.model
                    .states
                    .iter()
                    .map(|state| {
                        environment[state.0].ok_or_else(|| RuntimeError {
                            stop: None,
                            message: "internal error: action predicate has no successor binding"
                                .into(),
                            source: source.clone(),
                        })
                    })
                    .collect::<Result<Vec<_>, _>>()?,
            );
            let captures_successor = values
                .iter()
                .chain(environment.iter().flatten())
                .any(|value| matches!(value, Value::Function(_)));
            let relation_key = EvalCacheKey {
                symbol,
                arguments: values.to_vec(),
                captures: environment
                    .iter()
                    .enumerate()
                    .filter_map(|(id, value)| {
                        let input = matches!(
                            e.model.symbol(SymbolId(id)).kind,
                            SymbolKind::Parameter | SymbolKind::Local
                        ) || (captures_successor && e.state_indices[id].is_some());
                        (input && !parameters.contains(&SymbolId(id)))
                            .then(|| value.map(|value| (SymbolId(id), value)))
                            .flatten()
                    })
                    .collect(),
            };
            let cached = e.action_relations.with(|table| {
                table.context(before);
                if let Some(successors) = table.values.get(&relation_key) {
                    return Some(successors.contains(&after));
                }
                #[cfg(test)]
                {
                    table.generations += 1;
                }
                None
            });
            if let Some(contains) = cached {
                return Ok(Value::Bool(contains));
            }
            let mark = environment.mark();
            for (parameter, value) in parameters.iter().zip(&values) {
                environment.bind(parameter.0, Some(*value));
            }
            let transitions = e.action(
                body,
                before,
                environment,
                Some(Leaf {
                    symbol,
                    site_symbol: symbol,
                    arguments: values.into_vec(),
                    bindings: vec![],
                    instances: vec![],
                }),
                None,
                None,
            );
            environment.truncate(mark);
            let successors: HashSet<_> = transitions?
                .into_iter()
                .filter(|transition| transition.assertion.is_none())
                .map(|transition| transition.successor)
                .collect();
            let contains = successors.contains(&after);
            e.action_relations.with(|table| {
                table.context(before);
                if table.values.len() >= 256 {
                    table.values.clear();
                }
                table.values.insert(relation_key, successors);
            });
            Ok(Value::Bool(contains))
        },
        true,
    )
}
