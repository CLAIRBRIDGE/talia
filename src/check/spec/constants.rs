use super::*;

pub(in crate::check) fn constant_value(
    expression: &Expr,
    evaluator: &ConstantEvaluator<'_>,
    environment: &ConstantEnv,
    active: &mut BTreeSet<String>,
) -> std::result::Result<ConstantValue, ConstantError> {
    match &expression.kind {
        ExprKind::Parenthesized(value) => constant_value(value, evaluator, environment, active),
        ExprKind::Int(value) => value
            .parse()
            .map(ConstantValue::Int)
            .map_err(|_| ConstantError::Unknown),
        ExprKind::Bool(value) => Ok(ConstantValue::Bool(*value)),
        ExprKind::String(value) => Ok(ConstantValue::String(value.clone())),
        ExprKind::Unreachable(_) => Err(ConstantError::Unknown),
        ExprKind::Tuple(values) => Ok(ConstantValue::Tuple(
            values
                .iter()
                .map(|value| constant_value(value, evaluator, environment, active))
                .collect::<std::result::Result<_, _>>()?,
        )),
        ExprKind::Position(value, position) => {
            let ConstantValue::Tuple(values) =
                constant_value(value, evaluator, environment, active)?
            else {
                return Err(ConstantError::Unknown);
            };
            values.get(*position).cloned().ok_or(ConstantError::Unknown)
        }
        ExprKind::Name(name) => {
            if let Some(value) = environment.get(name) {
                return value.clone().ok_or(ConstantError::Unknown);
            }
            let Some(declaration) = evaluator.declaration(name) else {
                return Ok(ConstantValue::Symbol(name.clone()));
            };
            match &declaration.kind {
                DeclKind::State { .. } | DeclKind::Derived(_) => {
                    Err(ConstantError::State(name.clone()))
                }
                DeclKind::Const(value, _) => evaluator.constant(name, value, environment, active),
                DeclKind::Enum(values) => Ok(ConstantValue::Set(
                    values.iter().cloned().map(ConstantValue::Symbol).collect(),
                )),
                _ => Err(ConstantError::Unknown),
            }
        }
        ExprKind::Unary(operator, value) => {
            let value = constant_value(value, evaluator, environment, active)?;
            match (operator.as_str(), value) {
                ("-", ConstantValue::Int(value)) => value
                    .checked_neg()
                    .map(ConstantValue::Int)
                    .ok_or(ConstantError::Unknown),
                ("!", ConstantValue::Bool(value)) => Ok(ConstantValue::Bool(!value)),
                _ => Err(ConstantError::Unknown),
            }
        }
        ExprKind::Binary(operator, left, right) => {
            let left = constant_value(left, evaluator, environment, active)?;
            let right = constant_value(right, evaluator, environment, active)?;
            binary_value(operator, left, right)
        }
        ExprKind::Call(callee, arguments) => {
            let Some(name) = call_name(callee) else {
                return Err(ConstantError::Unknown);
            };
            if !evaluator.authored_call(expression)
                && let Some(value) =
                    builtin_value(&name, arguments, evaluator, environment, active)?
            {
                return Ok(value);
            }
            let Some(declaration) = evaluator.declaration(&name) else {
                return Err(ConstantError::Unknown);
            };
            let DeclKind::Fn(function) = &declaration.kind else {
                return Err(ConstantError::Unknown);
            };
            let parameters = &function.parameters;
            let body = &function.body;
            evaluator.touch(&name);
            if parameters.len() != arguments.len() || active.contains(&name) {
                return Err(ConstantError::Unknown);
            }
            let mut inner = environment.clone();
            for (parameter, argument) in parameters.iter().zip(arguments) {
                let value = constant_value(argument, evaluator, environment, active)?;
                inner.insert(parameter.name.clone(), Some(value));
            }
            active.insert(name.clone());
            let result = constant_block(body, evaluator, &inner, active);
            active.remove(&name);
            result
        }
        ExprKind::Index(collection, key) => {
            let collection = constant_value(collection, evaluator, environment, active)?;
            let key = constant_value(key, evaluator, environment, active)?;
            match (collection, key) {
                (ConstantValue::Map(values), key) => {
                    values.get(&key).cloned().ok_or(ConstantError::Unknown)
                }
                (ConstantValue::List(values), ConstantValue::Int(index)) => usize::try_from(index)
                    .ok()
                    .and_then(|index| values.get(index).cloned())
                    .ok_or(ConstantError::Unknown),
                _ => Err(ConstantError::Unknown),
            }
        }
        ExprKind::Slice(collection, low, high) => {
            let ConstantValue::List(values) =
                constant_value(collection, evaluator, environment, active)?
            else {
                return Err(ConstantError::Unknown);
            };
            let mut bound = |value: &Option<Box<Expr>>, default: usize| {
                let Some(value) = value else {
                    return Ok(default);
                };
                let ConstantValue::Int(value) =
                    constant_value(value, evaluator, environment, active)?
                else {
                    return Err(ConstantError::Unknown);
                };
                usize::try_from(value).map_err(|_| ConstantError::Unknown)
            };
            let low = bound(low, 0)?.min(values.len());
            let high = bound(high, values.len())?.min(values.len());
            Ok(ConstantValue::List(values[low.min(high)..high].to_vec()))
        }
        ExprKind::Member(record, field) => {
            let ConstantValue::Record(_, fields) =
                constant_value(record, evaluator, environment, active)?
            else {
                return Err(ConstantError::Unknown);
            };
            fields
                .into_iter()
                .find_map(|(name, value)| (name == *field).then_some(value))
                .ok_or(ConstantError::Unknown)
        }
        ExprKind::Record {
            constructor,
            copy,
            fields,
        } => {
            let mut values = if let Some(copy) = copy {
                let ConstantValue::Record(_, values) =
                    constant_value(copy, evaluator, environment, active)?
                else {
                    return Err(ConstantError::Unknown);
                };
                values.into_iter().collect::<BTreeMap<_, _>>()
            } else {
                BTreeMap::new()
            };
            for (name, value, _) in fields {
                values.insert(
                    name.clone(),
                    constant_value(value, evaluator, environment, active)?,
                );
            }
            Ok(ConstantValue::Record(
                constructor.clone(),
                values.into_iter().collect(),
            ))
        }
        ExprKind::MapLiteral { spread, entries } => {
            let mut values = if let Some(spread) = spread {
                let ConstantValue::Map(values) =
                    constant_value(spread, evaluator, environment, active)?
                else {
                    return Err(ConstantError::Unknown);
                };
                values
            } else {
                BTreeMap::new()
            };
            for (key, value) in entries {
                let key = constant_value(key, evaluator, environment, active)?;
                let value = constant_value(value, evaluator, environment, active)?;
                if values.insert(key, value).is_some() && spread.is_none() {
                    return Err(ConstantError::Unknown);
                }
            }
            Ok(ConstantValue::Map(values))
        }
        ExprKind::SetFilter { binders, predicate } => {
            let mut result = BTreeSet::new();
            constant_environments(
                binders,
                evaluator,
                environment,
                active,
                false,
                false,
                &mut |inner, values, active| {
                    if constant_block(predicate, evaluator, inner, active)?
                        == ConstantValue::Bool(true)
                    {
                        result.insert(selected_value(values));
                    }
                    Ok(())
                },
            )?;
            Ok(ConstantValue::Set(result))
        }
        ExprKind::SetMap {
            binders,
            value,
            predicate,
        } => {
            let mut result = BTreeSet::new();
            constant_environments(
                binders,
                evaluator,
                environment,
                active,
                false,
                true,
                &mut |inner, _, active| {
                    if let Some(predicate) = predicate
                        && constant_block(predicate, evaluator, inner, active)?
                            != ConstantValue::Bool(true)
                    {
                        return Ok(());
                    }
                    result.insert(constant_value(value, evaluator, inner, active)?);
                    Ok(())
                },
            )?;
            Ok(ConstantValue::Set(result))
        }
        ExprKind::ListFilter { binders, predicate } => {
            let mut result = Vec::new();
            constant_environments(
                binders,
                evaluator,
                environment,
                active,
                true,
                false,
                &mut |inner, values, active| {
                    if constant_block(predicate, evaluator, inner, active)?
                        == ConstantValue::Bool(true)
                    {
                        result.push(selected_value(values));
                    }
                    Ok(())
                },
            )?;
            Ok(ConstantValue::List(result))
        }
        ExprKind::ListMap {
            binders,
            value,
            predicate,
        } => {
            let mut result = Vec::new();
            constant_environments(
                binders,
                evaluator,
                environment,
                active,
                true,
                false,
                &mut |inner, _, active| {
                    if let Some(predicate) = predicate
                        && constant_block(predicate, evaluator, inner, active)?
                            != ConstantValue::Bool(true)
                    {
                        return Ok(());
                    }
                    result.push(constant_value(value, evaluator, inner, active)?);
                    Ok(())
                },
            )?;
            Ok(ConstantValue::List(result))
        }
        ExprKind::Map { binders, value } => {
            let mut result = BTreeMap::new();
            constant_environments(
                binders,
                evaluator,
                environment,
                active,
                false,
                false,
                &mut |inner, keys, active| {
                    result.insert(
                        selected_value(keys),
                        constant_block(value, evaluator, inner, active)?,
                    );
                    Ok(())
                },
            )?;
            Ok(ConstantValue::Map(result))
        }
        ExprKind::Case(value, arms) => {
            let value = constant_value(value, evaluator, environment, active)?;
            let (pattern, body) = arms
                .iter()
                .find(|(candidate, _)| {
                    constant_pattern_environment(candidate, &value, environment).is_some()
                })
                .ok_or(ConstantError::Unknown)?;
            let inner = constant_pattern_environment(pattern, &value, environment)
                .ok_or(ConstantError::Unknown)?;
            constant_block(body, evaluator, &inner, active)
        }
        ExprKind::Quant {
            universal,
            binder,
            pattern,
            domain,
            value,
            temporal: false,
            ..
        } => {
            let domain = constant_set(constant_value(domain, evaluator, environment, active)?)?;
            for item in domain {
                let mut inner = environment.clone();
                inner.insert(binder.clone(), Some(item.clone()));
                if let Some(pattern) = pattern {
                    let Some(pattern_environment) =
                        constant_pattern_environment(pattern, &item, &inner)
                    else {
                        continue;
                    };
                    inner = pattern_environment;
                }
                let ConstantValue::Bool(result) = constant_block(value, evaluator, &inner, active)?
                else {
                    return Err(ConstantError::Unknown);
                };
                if result != *universal {
                    return Ok(ConstantValue::Bool(!*universal));
                }
            }
            Ok(ConstantValue::Bool(*universal))
        }
        ExprKind::Quant { temporal: true, .. }
        | ExprKind::Lambda(..)
        | ExprKind::Temporal(..)
        | ExprKind::Prime(_)
        | ExprKind::After(_) => Err(ConstantError::Unknown),
    }
}

fn selected_value(values: &[ConstantValue]) -> ConstantValue {
    if values.len() == 1 {
        values[0].clone()
    } else {
        ConstantValue::Tuple(values.to_vec())
    }
}
