use super::*;

pub(in crate::explore) struct CompiledLambda {
    pub(in crate::explore) names: Box<[SymbolId]>,
    pub(in crate::explore) ranged_parameters: bool,
    pub(in crate::explore) ranged_result: bool,
}

pub(super) fn lambda<'a>(builder: &mut Builder<'_, 'a>, id: ExprId, body: ExprId) -> Node<'a> {
    builder.node(body);
    let names = captured_names(builder.explorer, id);
    let model = builder.explorer.model;
    let ExprKind::Lambda { parameters, .. } = &model.expression(id).kind else {
        unreachable!("a lambda node is built from a lambda expression")
    };
    let compiled = CompiledLambda {
        names: names.clone().into_boxed_slice(),
        ranged_parameters: parameters
            .iter()
            .any(|parameter| model.refinements.contains_key(parameter)),
        ranged_result: model.lambda_results.contains_key(&id),
    };
    builder.lambdas.insert(id, compiled);
    let source = builder.explorer.model.expression(id).origin.clone();
    let f = guarded(
        move |e, _, b, _| {
            let values = names
                .iter()
                .map(|name| {
                    b[name.0].ok_or_else(|| RuntimeError {
                        stop: None,
                        message: format!(
                            "internal error: a lambda reads '{}', which has no value where the lambda is made",
                            e.model.symbol(*name).source_name
                        ),
                        source: source.clone(),
                    })
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(Value::Function(FunctionValue::Lambda(
                e.arena.values_from_slice(&values),
                id,
            )))
        },
        false,
    );
    Node::Value(f)
}

fn captured_names(explorer: &Explorer<'_>, id: ExprId) -> Vec<SymbolId> {
    let model = explorer.model;
    let mut reads = BTreeSet::new();
    let mut bound = BTreeSet::new();
    let mut seen = HashSet::default();
    let mut stack = vec![id];
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        if let Some(contracts) = model.inlined_requires.get(&id) {
            stack.extend(contracts.iter().map(|contract| contract.condition));
        }
        match &model.expression(id).kind {
            ExprKind::Name(symbol) => {
                reads.insert(*symbol);
            }
            ExprKind::Literal(_)
            | ExprKind::Operator(_)
            | ExprKind::Prime(_)
            | ExprKind::Unreachable(_) => {}
            ExprKind::Lambda { parameters, body } => {
                bound.extend(parameters.iter().copied());
                stack.push(*body);
            }
            ExprKind::After(value)
            | ExprKind::Unary(_, value)
            | ExprKind::Position(value, _)
            | ExprKind::Field(value, _) => stack.push(*value),
            ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                stack.extend([*left, *right]);
            }
            ExprKind::Call(_, values) | ExprKind::Builtin(_, values) | ExprKind::Tuple(values) => {
                stack.extend(values.iter().copied());
            }
            ExprKind::Apply(function, arguments) => {
                stack.push(*function);
                stack.extend(arguments.iter().copied());
            }
            ExprKind::Record(fields) | ExprKind::Message { fields, .. } => {
                stack.extend(fields.iter().map(|(_, value)| *value));
            }
            ExprKind::RecordUpdate { source, fields } => {
                stack.push(*source);
                stack.extend(fields.iter().map(|(_, value)| *value));
            }
            ExprKind::MapLiteral(entries) => {
                stack.extend(entries.iter().flat_map(|(key, value)| [*key, *value]));
            }
            ExprKind::MapUpdate {
                source, entries, ..
            } => {
                stack.push(*source);
                stack.extend(entries.iter().flat_map(|(key, value)| [*key, *value]));
            }
            ExprKind::Map { binders, value }
            | ExprKind::SetFilter {
                binders,
                predicate: value,
            } => {
                for (binder, domain) in binders {
                    bound.insert(*binder);
                    stack.push(*domain);
                }
                stack.push(*value);
            }
            ExprKind::SetMap {
                binders,
                value,
                predicate,
            } => {
                for (binder, domain) in binders {
                    bound.insert(*binder);
                    stack.push(*domain);
                }
                stack.push(*value);
                stack.extend(*predicate);
            }
            ExprKind::Quant {
                binder,
                domain,
                value,
                ..
            } => {
                bound.insert(*binder);
                stack.extend([*domain, *value]);
            }
            ExprKind::Case { value, arms } => {
                stack.push(*value);
                for (pattern, arm) in arms {
                    match pattern {
                        Pattern::Record { bindings, .. } => {
                            bound.extend(bindings.iter().map(|(_, symbol)| *symbol));
                        }
                        Pattern::Tuple { bindings } => {
                            bound.extend(bindings.iter().map(|(_, symbol)| *symbol));
                        }
                        Pattern::Bool(_) | Pattern::Enum { .. } | Pattern::Otherwise => {}
                    }
                    stack.push(*arm);
                }
            }
        }
    }
    reads
        .into_iter()
        .filter(|symbol| {
            !bound.contains(symbol)
                && model.symbol(*symbol).kind == SymbolKind::Local
                && explorer.definitions[symbol.0].is_none()
                && explorer.state_indices[symbol.0].is_none()
        })
        .collect()
}
