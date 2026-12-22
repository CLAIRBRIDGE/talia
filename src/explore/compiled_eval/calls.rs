use super::*;

mod action_calls;
mod application;
mod builtins;
pub(super) mod lambdas;
use action_calls::action;
use application::application;
use builtins::builtin_node;
pub(super) use builtins::typed;

pub(super) fn build<'a>(builder: &mut Builder<'_, 'a>, id: ExprId) -> Option<Node<'a>> {
    let expression = builder.explorer.model.expression(id);
    let source = expression.origin.clone();
    let ty = expression.ty.clone();
    let f = match expression.kind.clone() {
        ExprKind::Name(symbol) if builder.explorer.state_indices[symbol.0].is_none() => {
            match builder.explorer.definitions[symbol.0] {
                Some(DefinitionKind::Value(body) | DefinitionKind::Reach(body)) => {
                    definition(builder, symbol, *body)
                }
                Some(DefinitionKind::Enum(variants)) => {
                    let len = variants.len();
                    guarded(
                        move |e, _, b, _| {
                            if let Some(value) = b[symbol.0] {
                                return Ok(value);
                            }
                            Ok(Value::Set(
                                (0..len)
                                    .map(|variant| Value::Enum(symbol, variant))
                                    .collect_set(e.arena),
                            ))
                        },
                        false,
                    )
                }
                _ => guarded(
                    move |_, _, b, _| {
                        b[symbol.0].ok_or_else(|| RuntimeError {
                            stop: None,
                            message: "value has no runtime binding".into(),
                            source: source.clone(),
                        })
                    },
                    false,
                ),
            }
        }
        ExprKind::Call(symbol, arguments)
            if builder.explorer.library_functions[symbol.0].is_some() =>
        {
            let function = builder.explorer.library_functions[symbol.0]
                .as_ref()
                .unwrap()
                .clone();
            let arguments: Vec<_> = arguments.iter().map(|&id| builder.node(id)).collect();
            guarded(
                move |e, s, b, c| {
                    let values = arguments
                        .iter()
                        .map(|node| node.eval(e, s, b, c))
                        .collect::<Result<Arguments<'a>, _>>()?;
                    function.run(e, &values, c, &source)
                },
                true,
            )
        }
        ExprKind::Call(symbol, arguments) => match builder.explorer.definitions[symbol.0] {
            Some(DefinitionKind::Function { parameters, body }) => call(
                builder,
                id,
                symbol,
                &arguments,
                parameters.clone(),
                *body,
                source,
            ),
            Some(DefinitionKind::Action { parameters, body }) => action(
                builder,
                symbol,
                &arguments,
                parameters.clone(),
                *body,
                source,
            ),
            _ => unreachable!("checked call resolves to function or action"),
        },
        ExprKind::Apply(function, arguments) => application(builder, function, &arguments, source),
        ExprKind::Lambda { body, .. } => return Some(lambdas::lambda(builder, id, body)),
        ExprKind::Operator(symbol) => guarded(
            move |_, _, _, _| Ok(Value::Function(FunctionValue::Named(symbol, id))),
            false,
        ),
        ExprKind::Builtin(builtin, arguments) => {
            return builtin_node(builder, builtin, &arguments, source, &ty);
        }
        _ => return None,
    };
    Some(typed(&ty, f))
}

fn body<'a>(
    e: &Explorer<'a>,
    id: ExprId,
    s: Option<&State<'a>>,
    b: &mut Environment<'a>,
    c: &mut EvalCache<'a>,
) -> Result<Value<'a>, RuntimeError> {
    e.compiled[id.0]
        .as_ref()
        .expect("compiled definition body")
        .eval(e, s, b, c)
}

fn definition<'a>(
    builder: &Builder<'_, 'a>,
    symbol: SymbolId,
    value: ExprId,
) -> Thunk<'a, Value<'a>> {
    let derived = matches!(
        builder.explorer.model.symbol(symbol).kind,
        SymbolKind::Derived | SymbolKind::Property
    );
    guarded(
        move |e, s, b, c| {
            if !derived && let Some(value) = b[symbol.0] {
                return Ok(value);
            }
            let derived_key = derived.then(|| e.constants.derived.key(e.model, symbol, b));
            if let Some(result) = derived_key
                .as_ref()
                .and_then(|key| e.constants.derived.get(s, key))
            {
                return Ok(result);
            }
            let key = constants::Constants::key(e.model, symbol, b);
            if let Some(result) = key.as_ref().and_then(|key| e.constants.get(key)) {
                b[symbol.0] = Some(result);
                return Ok(result);
            }
            if !derived {
                e.poll_stop()?;
            }
            let result = body(e, value, s, b, c)?;
            if let Some(key) = key {
                e.constants.insert(key, result);
            }
            if let Some(key) = derived_key {
                e.constants.derived.insert(s, key, result);
            } else {
                b[symbol.0] = Some(result);
            }
            Ok(result)
        },
        false,
    )
}

#[allow(clippy::too_many_arguments)]
fn validate<'a>(
    e: &Explorer<'a>,
    symbol: SymbolId,
    result: bool,
    value: &Value<'a>,
    s: Option<&State<'a>>,
    b: &mut Environment<'a>,
    c: &mut EvalCache<'a>,
    source: &Span,
) -> Result<(), RuntimeError> {
    let metadata = e.model.symbol(symbol);
    let (ty, refinement) = if result {
        let Some(refinement) = e.model.result_refinements.get(&symbol) else {
            return Ok(());
        };
        (&metadata.signature.as_ref().unwrap().result, refinement)
    } else {
        (
            metadata.ty.as_ref().unwrap(),
            e.model
                .refinements
                .get(&symbol)
                .unwrap_or(&core::Refinement::None),
        )
    };
    if !e.has_ranges(ty, refinement, &mut BTreeSet::new())
        || c.validations.contains(&(symbol, *value))
    {
        return Ok(());
    }
    let label = if result {
        format!("{} return value", metadata.source_name)
    } else {
        metadata.source_name.clone()
    };
    e.check_refinement(ty, refinement, value, s, b, source, &label)?;
    c.validations.insert((symbol, *value));
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn call<'a>(
    builder: &mut Builder<'_, 'a>,
    id: ExprId,
    symbol: SymbolId,
    arguments: &[ExprId],
    parameters: Vec<SymbolId>,
    value: ExprId,
    source: Span,
) -> Thunk<'a, Value<'a>> {
    let arguments: Vec<_> = arguments
        .iter()
        .map(|&id| {
            (
                builder.node(id),
                builder.explorer.model.expression(id).origin.clone(),
            )
        })
        .collect();
    let requires = builder
        .explorer
        .model
        .function_contracts
        .get(&symbol)
        .is_some_and(|contract| contract.requires.is_some());
    let recursive = builder.explorer.model.recursive_calls.get(&id).cloned();
    let contract = recursive
        .as_ref()
        .map(|call| builder.explorer.model.function_contracts[&call.function].clone());
    let body_source = builder.explorer.model.expression(value).origin.clone();
    let memo = !matches!(
        builder.explorer.model.expression(value).kind,
        ExprKind::Literal(_)
    );
    guarded(
        move |e, s, b, c| {
            let error = |message: &str| RuntimeError {
                stop: None,
                message: message.into(),
                source: source.clone(),
            };
            let values = arguments
                .iter()
                .map(|(node, _)| node.eval(e, s, b, c))
                .collect::<Result<Arguments<'a>, _>>()?;
            e.poll_work()?;
            crate::count!(user_function_calls);
            let key = (memo && !e.no_memo).then(|| {
                let captures = if values
                    .iter()
                    .any(|value| matches!(value, Value::Function(FunctionValue::Lambda(..))))
                {
                    {
                        b.iter()
                            .enumerate()
                            .filter_map(|(symbol, value)| {
                                value.map(|value| (SymbolId(symbol), value))
                            })
                            .collect()
                    }
                } else {
                    Default::default()
                };
                let mut arguments = crate::explore::scratch::take_values();
                arguments.extend(values.iter().copied());
                EvalCacheKey {
                    symbol,
                    arguments,
                    captures,
                }
            });
            for (((_, source), parameter), value) in arguments.iter().zip(&parameters).zip(&values)
            {
                validate(e, *parameter, false, value, s, b, c, source)?;
            }
            let contract_call = recursive.as_ref();
            let caller_measure = if let Some(call) = contract_call
                && let Some(measure) = contract.as_ref().unwrap().decreases
            {
                let saved = c
                    .measures
                    .last()
                    .filter(|(symbol, _)| *symbol == call.function)
                    .and_then(|(_, measure)| *measure);
                Some(if let Some(saved) = saved {
                    saved
                } else {
                    #[cfg(test)]
                    {
                        c.measure_evaluations += 1;
                    }
                    let measured = i64::extract(body(e, measure, s, b, c)?);
                    if let Some((symbol, saved)) = c.measures.last_mut()
                        && *symbol == call.function
                    {
                        *saved = Some(measured);
                    }
                    measured
                })
            } else {
                None
            };
            let caller_value = contract_call.and_then(|call| {
                call.kind
                    .is_some()
                    .then(|| b[call.parameter.unwrap().0].unwrap())
            });
            let mark = b.mark();
            for (parameter, value) in parameters.iter().zip(values) {
                b.bind(parameter.0, Some(value));
            }
            let mut callee_measure = None;
            let hit = std::cell::Cell::new(false);
            let result = (|| {
                if recursive.is_none() && requires {
                    e.check_requires(symbol, s, b, c, &source)?;
                }
                if recursive.is_some() && c.recursion_depth >= RECURSION_DEPTH_LIMIT {
                    return Err(error(&format!(
                        "recursive evaluation exceeded the depth limit of {RECURSION_DEPTH_LIMIT} calls"
                    )));
                }
                if let Some(recursive) = contract_call {
                    let contract = contract.as_ref().unwrap();
                    let source_name = &e.model.symbol(symbol).source_name;
                    if let Some(requires) = contract.requires
                        && !bool::extract(body(e, requires, s, b, c)?)
                    {
                        return Err(error(&format!(
                            "recursive call to '{source_name}' violates requires"
                        )));
                    }
                    if let Some(decreases) = contract.decreases {
                        #[cfg(test)]
                        {
                            c.measure_evaluations += 1;
                        }
                        let callee = i64::extract(body(e, decreases, s, b, c)?);
                        callee_measure = Some(callee);
                        if callee < 0 {
                            return Err(error(&format!(
                                "recursive call to '{source_name}' has a negative decreases measure"
                            )));
                        }
                        if callee >= caller_measure.unwrap() {
                            return Err(error(&format!(
                                "recursive call to '{source_name}' does not decrease"
                            )));
                        }
                    } else {
                        let parameter_symbol = recursive.parameter.unwrap();
                        let position = parameters
                            .iter()
                            .position(|parameter| *parameter == parameter_symbol)
                            .expect("recursive parameter belongs to function");
                        let callee = b[parameters[position].0].as_ref().unwrap();
                        let caller = caller_value.as_ref().unwrap();
                        let smaller = match recursive.kind.unwrap() {
                            core::StructuralKind::List => {
                                matches!((callee, caller), (Value::List(next), Value::List(previous)) if next.len() < previous.len())
                            }
                            core::StructuralKind::Set => {
                                matches!((callee, caller), (Value::Set(next), Value::Set(previous)) if next.len() < previous.len())
                            }
                            core::StructuralKind::Natural => {
                                matches!((callee, caller), (Value::Int(next), Value::Int(previous)) if *next >= 0 && next < previous)
                            }
                        };
                        if !smaller {
                            let parameter = &e.model.symbol(parameter_symbol).source_name;
                            return Err(error(&format!(
                                "recursive call to '{source_name}' does not structurally shrink parameter '{parameter}'"
                            )));
                        }
                    }
                }
                if let Some(value) = key.as_ref().and_then(|key| c.values.get(key)) {
                    crate::count!(user_function_memo_hits);
                    hit.set(true);
                    return Ok(*value);
                }
                if recursive.is_some() {
                    c.recursion_depth += 1;
                }
                c.measures.push((symbol, callee_measure));
                #[cfg(test)]
                {
                    c.body_evaluations += 1;
                }
                let result = body(e, value, s, b, c);
                c.measures.pop();
                if recursive.is_some() {
                    c.recursion_depth -= 1;
                }
                result
            })();
            b.truncate(mark);
            let result = result?;
            validate(e, symbol, true, &result, s, b, c, &body_source)?;
            if let Some(mut key) = key {
                if hit.get() {
                    crate::explore::scratch::put_values(key.arguments);
                } else {
                    let stored = EvalCacheKey {
                        symbol: key.symbol,
                        arguments: key.arguments.clone(),
                        captures: std::mem::take(&mut key.captures),
                    };
                    crate::explore::scratch::put_values(key.arguments);
                    c.values.insert(stored, result);
                }
            }
            Ok(result)
        },
        true,
    )
}
