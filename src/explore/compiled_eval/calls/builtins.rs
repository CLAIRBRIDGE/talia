use super::*;

fn integer_unary<'a, F>(value: Thunk<'a, i64>, source: Span, record: bool, operation: F) -> Node<'a>
where
    F: Fn(i64) -> Result<i64, &'static str> + Send + Sync + 'a,
{
    Node::Int(guarded(
        move |e, s, b, c| {
            let value = operation(value(e, s, b, c)?).map_err(|message| RuntimeError {
                stop: None,
                message: message.into(),
                source: source.clone(),
            })?;
            if record {
                e.integer_range.record(value, &source);
            }
            Ok(value)
        },
        false,
    ))
}

fn integer_binary<'a, F>(
    left: Thunk<'a, i64>,
    right: Thunk<'a, i64>,
    source: Span,
    record: bool,
    operation: F,
) -> Node<'a>
where
    F: Fn(i64, i64) -> Result<i64, &'static str> + Send + Sync + 'a,
{
    Node::Int(guarded(
        move |e, s, b, c| {
            let left = left(e, s, b, c)?;
            let right = right(e, s, b, c)?;
            let value = operation(left, right).map_err(|message| RuntimeError {
                stop: None,
                message: message.into(),
                source: source.clone(),
            })?;
            if record {
                e.integer_range.record(value, &source);
            }
            Ok(value)
        },
        false,
    ))
}

fn builtin_with<'a, F>(
    builder: &mut Builder<'_, 'a>,
    arguments: &[ExprId],
    source: Span,
    ty: &ValueType,
    operation: F,
) -> Node<'a>
where
    F: Fn(
            &Explorer<'a>,
            &[Value<'a>],
            Option<&State<'a>>,
            &mut Environment<'a>,
            &mut EvalCache<'a>,
            &Span,
        ) -> Result<Value<'a>, RuntimeError>
        + Send
        + Sync
        + 'a,
{
    let arguments: Vec<_> = arguments.iter().map(|&id| builder.node(id)).collect();
    typed(
        ty,
        guarded(
            move |e, s, b, c| {
                let values = arguments
                    .iter()
                    .map(|node| node.eval(e, s, b, c))
                    .collect::<Result<Arguments<'a>, _>>()?;
                operation(e, &values, s, b, c, &source)
            },
            false,
        ),
    )
}

pub(super) fn builtin_node<'a>(
    builder: &mut Builder<'_, 'a>,
    builtin: Builtin,
    arguments: &[ExprId],
    source: Span,
    ty: &ValueType,
) -> Option<Node<'a>> {
    Some(match builtin {
        Builtin::Div | Builtin::Mod | Builtin::Pow => {
            let left = builder.operand(arguments[0]);
            let right = builder.operand(arguments[1]);
            let op = match builtin {
                Builtin::Div => Binary::Div,
                Builtin::Mod => Binary::Mod,
                Builtin::Pow => Binary::Pow,
                _ => unreachable!(),
            };
            Node::Int(ops::arithmetic(op, left, right, source))
        }
        Builtin::Min | Builtin::Max => {
            let left = builder.node(arguments[0]).int();
            let right = builder.node(arguments[1]).int();
            integer_binary(left, right, source, true, move |left, right| {
                Ok(if builtin == Builtin::Min {
                    left.min(right)
                } else {
                    left.max(right)
                })
            })
        }
        Builtin::Abs => integer_unary(builder.node(arguments[0]).int(), source, true, |value| {
            value.checked_abs().ok_or(NATIVE_INTEGER_LIMIT)
        }),
        Builtin::BitAnd | Builtin::BitXor => {
            let left = builder.node(arguments[0]).int();
            let right = builder.node(arguments[1]).int();
            integer_binary(left, right, source, false, move |left, right| {
                Ok(if builtin == Builtin::BitAnd {
                    left & right
                } else {
                    left ^ right
                })
            })
        }
        Builtin::IntDiv => {
            let left = builder.node(arguments[0]).int();
            let right = builder.node(arguments[1]).int();
            integer_binary(left, right, source, false, |left, right| {
                left.checked_div(right).ok_or(NATIVE_INTEGER_LIMIT)
            })
        }
        Builtin::CommonPowerOfTwo => {
            let left = builder.node(arguments[0]).int();
            let right = builder.node(arguments[1]).int();
            integer_binary(left, right, source, false, |left, right| {
                let mut factor = 1_i64;
                for shift in 1..63 {
                    let power = 1_i64 << shift;
                    if left % power == 0 && right % power == 0 {
                        factor = power;
                    }
                }
                Ok(factor)
            })
        }
        Builtin::IsPowerOfTwo => {
            let value = builder.node(arguments[0]).int();
            Node::Bool(guarded(
                move |e, s, b, c| {
                    let value = value(e, s, b, c)?;
                    Ok(value > 0 && value.count_ones() == 1)
                },
                false,
            ))
        }
        Builtin::Range => builtin_with(builder, arguments, source, ty, |e, values, _, _, _, _| {
            let (Value::Int(start), Value::Int(end)) = (values[0], values[1]) else {
                unreachable!()
            };
            Ok(Value::Set(if start <= end {
                e.integer_set(start, end)?
            } else {
                ValueSet::empty(e.arena)
            }))
        }),
        Builtin::ChoiceGuard => {
            let constant_domain = builder.explorer.model.constant_domain(arguments[0]);
            builtin_with(
                builder,
                arguments,
                source,
                ty,
                move |e, values, _, _, _, source| {
                    if e.set_value(&values[0], source)?.is_empty() && constant_domain {
                        return Err(RuntimeError {
                            stop: None,
                            message: "choose has no candidates (empty choice)".into(),
                            source: source.clone(),
                        });
                    }
                    Ok(Value::Bool(true))
                },
            )
        }
        Builtin::BagSum => builtin_with(
            builder,
            arguments,
            source,
            ty,
            |e, values, _, _, _, source| {
                let map = e.map_value(&values[0], source)?;
                let error = || RuntimeError {
                    stop: None,
                    message: NATIVE_INTEGER_LIMIT.into(),
                    source: source.clone(),
                };
                let mut sum = 0_i64;
                for (key, count) in map.iter() {
                    e.poll_work()?;
                    let (Value::Int(key), Value::Int(count)) = (key, count) else {
                        unreachable!("typed bag sum")
                    };
                    sum = sum
                        .checked_add(key.checked_mul(*count).ok_or_else(error)?)
                        .ok_or_else(error)?;
                }
                Ok(Value::Int(sum))
            },
        ),
        Builtin::FoldSet => builtin_with(
            builder,
            arguments,
            source,
            ty,
            |e, values, s, b, c, source| {
                let set = e.set_value(&values[0], source)?;
                let mut elements = set.iter().copied().collect::<Vec<_>>();
                elements.sort_by_cached_key(|value| e.order_key(*value, &mut c.ordering));
                let mut result = values[2];
                for element in elements {
                    e.poll_work()?;
                    result =
                        e.apply_function_value(&values[1], [result, element], s, b, c, source)?;
                }
                Ok(result)
            },
        ),
        Builtin::FoldFunctionOn | Builtin::FoldFunction => builtin_with(
            builder,
            arguments,
            source,
            ty,
            move |e, values, s, b, c, source| {
                let map = e.map_value(&values[0], source)?;
                let mut keys = if builtin == Builtin::FoldFunctionOn {
                    e.set_value(&values[1], source)?
                        .iter()
                        .copied()
                        .collect::<Vec<_>>()
                } else {
                    map.keys().copied().collect::<Vec<_>>()
                };
                let (op, mut result) = if builtin == Builtin::FoldFunctionOn {
                    (&values[2], values[3])
                } else {
                    (&values[1], values[2])
                };
                keys.sort_by_cached_key(|value| e.order_key(*value, &mut c.ordering));
                for key in keys {
                    e.poll_work()?;
                    let value = map.get(&key).copied().ok_or_else(|| RuntimeError {
                        stop: None,
                        message: "map lookup key is absent".into(),
                        source: source.clone(),
                    })?;
                    result = e.apply_function_value(op, [result, value], s, b, c, source)?;
                }
                Ok(result)
            },
        ),
        Builtin::SumBy => builtin_with(
            builder,
            arguments,
            source,
            ty,
            |e, values, s, b, c, source| {
                let set = e.set_value(&values[0], source)?;
                let mut elements = set.iter().copied().collect::<Vec<_>>();
                elements.sort_by_cached_key(|value| e.order_key(*value, &mut c.ordering));
                let mut result = 0_i64;
                for element in elements {
                    e.poll_work()?;
                    let projected =
                        e.apply_function_value(&values[1], [element], s, b, c, source)?;
                    let Value::Int(projected) = projected else {
                        unreachable!("typed sum_by projection")
                    };
                    result = result.checked_add(projected).ok_or_else(|| RuntimeError {
                        stop: None,
                        message: NATIVE_INTEGER_LIMIT.into(),
                        source: source.clone(),
                    })?;
                }
                Ok(e.integer(result, source))
            },
        ),
        Builtin::FoldList => builtin_with(
            builder,
            arguments,
            source,
            ty,
            |e, values, s, b, c, source| {
                let Value::List(elements) = values[0] else {
                    unreachable!("typed list fold")
                };
                let mut result = values[2];
                for element in &elements {
                    e.poll_work()?;
                    result =
                        e.apply_function_value(&values[1], [result, *element], s, b, c, source)?;
                }
                Ok(result)
            },
        ),
        _ => return None,
    })
}

pub(in crate::explore::compiled_eval) fn typed<'a>(
    ty: &ValueType,
    f: Thunk<'a, Value<'a>>,
) -> Node<'a> {
    match ty {
        ValueType::Int => Node::Int(Arc::new(move |e, s, b, c| f(e, s, b, c).map(i64::extract))),
        ValueType::Bool => Node::Bool(Arc::new(move |e, s, b, c| f(e, s, b, c).map(bool::extract))),
        _ => Node::Value(f),
    }
}
