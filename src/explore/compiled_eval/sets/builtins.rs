use super::*;

fn unary<'a, T: 'a, F>(value: Node<'a>, operation: F) -> Thunk<'a, T>
where
    F: Fn(&Explorer<'a>, Value<'a>, &mut EvalCache<'a>) -> Result<T, RuntimeError>
        + Send
        + Sync
        + 'a,
{
    let value = value.value();
    guarded(
        move |e, s, b, c| {
            let value = value(e, s, b, c)?;
            operation(e, value, c)
        },
        false,
    )
}

fn binary<'a, T: 'a, F>(left: Node<'a>, right: Node<'a>, operation: F) -> Thunk<'a, T>
where
    F: Fn(&Explorer<'a>, Value<'a>, Value<'a>, &mut EvalCache<'a>) -> Result<T, RuntimeError>
        + Send
        + Sync
        + 'a,
{
    let left = left.value();
    let right = right.value();
    guarded(
        move |e, s, b, c| {
            let left = left(e, s, b, c)?;
            let right = right(e, s, b, c)?;
            operation(e, left, right, c)
        },
        false,
    )
}

fn ordered<'a, const MAX: bool>(
    value: Node<'a>,
    domain: ExprId,
    source: Span,
) -> Thunk<'a, Value<'a>> {
    unary(value, move |e, value, _| {
        let ValueType::Set(element) = &e.model.expression(domain).ty else {
            unreachable!("typed ordered set")
        };
        let set = e.set_value(&value, &source)?;
        let selected = if MAX {
            set.iter()
                .max_by(|left, right| e.value_order(element, left, right))
        } else {
            set.iter()
                .min_by(|left, right| e.value_order(element, left, right))
        };
        selected.copied().ok_or_else(|| RuntimeError {
            stop: None,
            message: if MAX {
                "set.max requires a non-empty set"
            } else {
                "set.min requires a non-empty set"
            }
            .into(),
            source: source.clone(),
        })
    })
}

pub(super) fn builtin_node<'a>(
    builder: &mut Builder<'_, 'a>,
    id: ExprId,
    builtin: Builtin,
    arguments: &[ExprId],
    source: Span,
) -> Node<'a> {
    if builtin == Builtin::SetContains
        && !builder
            .explorer
            .model
            .inlined_requires
            .contains_key(&arguments[0])
    {
        match builder.explorer.model.expression(arguments[0]).kind.clone() {
            ExprKind::Binary(Binary::Range, start, end) => {
                let start = builder.node(start).int();
                let end = builder.node(end).int();
                let item = builder.node(arguments[1]).value();
                return Node::Bool(guarded(
                    move |e, s, b, c| {
                        let start = start(e, s, b, c)?;
                        let end = end(e, s, b, c)?;
                        let item = item(e, s, b, c)?;
                        Ok(matches!(item, Value::Int(item) if start <= item && item <= end))
                    },
                    false,
                ));
            }
            ExprKind::Builtin(Builtin::MapKeys, keys_arguments) => {
                let map = builder.node(keys_arguments[0]).value();
                let map_source = builder
                    .explorer
                    .model
                    .expression(arguments[0])
                    .origin
                    .clone();
                let item = builder.node(arguments[1]).value();
                return Node::Bool(guarded(
                    move |e, s, b, c| {
                        let map = map(e, s, b, c)?;
                        let map = e.map_value(&map, &map_source)?;
                        let item = item(e, s, b, c)?;
                        Ok(map.contains_key(&item))
                    },
                    false,
                ));
            }
            _ => {}
        }
    }

    if builtin == Builtin::SetUnion
        && !builder
            .explorer
            .model
            .inlined_requires
            .contains_key(&arguments[1])
        && let ExprKind::Builtin(Builtin::SetOf, items) =
            &builder.explorer.model.expression(arguments[1]).kind
        && items.len() == 1
    {
        let left = builder.node(arguments[0]);
        let ordinary = builder.node(arguments[1]);
        let item = builder.node(items[0]);
        return Node::Value(guarded(
            move |e, s, b, c| {
                let left = left.eval(e, s, b, c)?;
                if e.no_singleton_union {
                    let right = ordinary.eval(e, s, b, c)?;
                    return Ok(Value::Set(
                        e.set_value(&left, &source)?
                            .union(e.set_value(&right, &source)?),
                    ));
                }
                let item = item.eval(e, s, b, c)?;
                let Value::Set(mut set) = left else {
                    unreachable!("typed singleton union")
                };
                set.insert(item);
                Ok(Value::Set(set))
            },
            false,
        ));
    }
    if builtin == Builtin::SetDifference
        && let ExprKind::Builtin(Builtin::SetOf, items) =
            &builder.explorer.model.expression(arguments[1]).kind
        && items.len() == 1
    {
        let left = builder.node(arguments[0]);
        let item = builder.node(items[0]);
        return Node::Value(binary(left, item, move |e, left, item, _| {
            let mut set = *e.set_value(&left, &source)?;
            set.remove(&item);
            Ok(Value::Set(set))
        }));
    }

    if builtin == Builtin::SetContains
        && builder.explorer.literal_values[arguments[1].0].is_none()
        && !builder
            .explorer
            .model
            .inlined_requires
            .contains_key(&arguments[1])
        && let ValueType::Set(element) = &builder.explorer.model.expression(arguments[0]).ty
        && matches!(element.as_ref(), ValueType::Tuple(_))
        && let ExprKind::Tuple(items) = &builder.explorer.model.expression(arguments[1]).kind
    {
        let items = items.clone();
        let set = builder.node(arguments[0]).value();
        let ordinary = builder.node(arguments[1]).value();
        let items: Vec<_> = items
            .into_iter()
            .map(|id| builder.node(id).value())
            .collect();
        return Node::Bool(guarded(
            move |e, s, b, c| {
                let set = set(e, s, b, c)?;
                if e.no_tuple_membership {
                    let item = ordinary(e, s, b, c)?;
                    return Ok(e.set_value(&set, &source)?.contains(&item));
                }
                let needle = items
                    .iter()
                    .map(|item| item(e, s, b, c))
                    .collect::<Result<Arguments<'a>, _>>()?;
                Ok(e.set_value(&set, &source)?.contains_tuple(&needle))
            },
            false,
        ));
    }

    match builtin {
        Builtin::SetEmpty => Node::Value(Arc::new(move |e, _, _, _| {
            Ok(Value::Set(ValueSet::empty(e.arena)))
        })),
        Builtin::SetOf => {
            let children: Vec<_> = arguments
                .iter()
                .map(|id| builder.node(*id).value())
                .collect();
            Node::Value(guarded(
                move |e, s, b, c| {
                    let values = children
                        .iter()
                        .map(|child| child(e, s, b, c))
                        .collect::<Result<Vec<_>, _>>()?;
                    Ok(Value::Set(ValueSet::new(e.arena, values)))
                },
                false,
            ))
        }
        Builtin::SetInsert => {
            let set = builder.node(arguments[0]);
            let item = builder.node(arguments[1]);
            Node::Value(binary(set, item, move |_, set, item, _| {
                let Value::Set(mut set) = set else {
                    unreachable!("typed set insertion")
                };
                set.insert(item);
                Ok(Value::Set(set))
            }))
        }
        Builtin::SetRemove => {
            let set = builder.node(arguments[0]);
            let item = builder.node(arguments[1]);
            Node::Value(binary(set, item, move |_, set, item, _| {
                let Value::Set(mut set) = set else {
                    unreachable!("typed set removal")
                };
                set.remove(&item);
                Ok(Value::Set(set))
            }))
        }
        Builtin::SetContains => {
            let set = builder.value_operand(arguments[0]);
            let item = builder.value_operand(arguments[1]);
            Node::Bool(guarded(
                move |e, s, b, c| {
                    let set = set.get(e, s, b, c)?;
                    let item = item.get(e, s, b, c)?;
                    Ok(e.set_value(&set, &source)?.contains(&item))
                },
                false,
            ))
        }
        Builtin::SetIsEmpty => {
            let set = builder.node(arguments[0]);
            Node::Bool(unary(set, move |e, set, _| {
                Ok(e.set_value(&set, &source)?.is_empty())
            }))
        }
        Builtin::SetIsSubset => {
            let left = builder.node(arguments[0]);
            let right = builder.node(arguments[1]);
            Node::Bool(binary(left, right, move |e, left, right, _| {
                Ok(e.set_value(&left, &source)?
                    .is_subset(e.set_value(&right, &source)?))
            }))
        }
        Builtin::SetSize => {
            let set = builder.node(arguments[0]);
            Node::Int(unary(set, move |e, set, _| {
                let size =
                    i64::try_from(e.set_value(&set, &source)?.len()).map_err(|_| RuntimeError {
                        stop: None,
                        message: NATIVE_INTEGER_LIMIT.into(),
                        source: source.clone(),
                    })?;
                e.integer_range.record(size, &source);
                Ok(size)
            }))
        }
        Builtin::SetUnion | Builtin::SetIntersect | Builtin::SetDifference => {
            let left = builder.node(arguments[0]);
            let right = builder.node(arguments[1]);
            let operation = match builtin {
                Builtin::SetUnion => ValueSet::union,
                Builtin::SetIntersect => ValueSet::intersection,
                Builtin::SetDifference => ValueSet::difference,
                _ => unreachable!(),
            };
            Node::Value(binary(left, right, move |e, left, right, _| {
                let left = e.set_value(&left, &source)?;
                let right = e.set_value(&right, &source)?;
                Ok(Value::Set(operation(left, right)))
            }))
        }
        Builtin::SetPick => {
            let domain = arguments[0];
            if let Some(node) = first_true(builder, id, domain, &source) {
                return node;
            }
            let scalar_order = matches!(
                &builder.explorer.model.expression(domain).ty,
                ValueType::Set(element) if matches!(element.as_ref(), ValueType::Int | ValueType::Bool)
            );
            let set = builder.node(domain);
            let value = unary(set, move |e, set, c| {
                let set = e.set_value(&set, &source)?;
                let value = if scalar_order {
                    set.iter().next()
                } else {
                    set.iter()
                        .min_by_key(|value| e.order_key(**value, &mut c.ordering))
                };
                value.copied().ok_or_else(|| RuntimeError {
                    stop: None,
                    message: "pick has no element to choose (empty set)".into(),
                    source: source.clone(),
                })
            });
            typed(&builder.explorer.model.expression(id).ty, value)
        }
        Builtin::SetToList => {
            let domain = arguments[0];
            let set = builder.node(domain);
            Node::Value(unary(set, move |e, set, _| {
                let ValueType::Set(element) = &e.model.expression(domain).ty else {
                    unreachable!("typed set.to_list")
                };
                let mut values: Vec<_> = e.set_value(&set, &source)?.iter().copied().collect();
                values.sort_by(|left, right| e.value_order(element, left, right));
                Ok(Value::List(e.arena.values(values)))
            }))
        }
        Builtin::SetMax | Builtin::SetMin => {
            let domain = arguments[0];
            let set = builder.node(domain);
            let value = if builtin == Builtin::SetMax {
                ordered::<true>(set, domain, source)
            } else {
                ordered::<false>(set, domain, source)
            };
            typed(&builder.explorer.model.expression(id).ty, value)
        }
        Builtin::SetSubsets => {
            let set = builder.node(arguments[0]);
            Node::Value(unary(set, move |e, set, _| {
                let elements: Vec<_> = e.set_value(&set, &source)?.iter().copied().collect();
                let count = 1usize
                    .checked_shl(elements.len().try_into().unwrap_or(u32::MAX))
                    .ok_or_else(|| RuntimeError {
                        stop: None,
                        message: "set of subsets is too large".into(),
                        source: source.clone(),
                    })?;
                let mut subsets = Vec::new();
                for mask in 0..count {
                    e.poll_work()?;
                    let subset = elements
                        .iter()
                        .enumerate()
                        .filter(|(index, _)| mask & (1usize << index) != 0)
                        .map(|(_, value)| *value)
                        .collect_set(e.arena);
                    subsets.push(Value::Set(subset));
                }
                Ok(Value::Set(ValueSet::new(e.arena, subsets)))
            }))
        }
        _ => unreachable!("compiled set builtin"),
    }
}

fn first_true<'a>(
    builder: &mut Builder<'_, 'a>,
    id: ExprId,
    filter: ExprId,
    source: &Span,
) -> Option<Node<'a>> {
    let model = &builder.explorer.model;
    let ExprKind::SetFilter { binders, predicate } = &model.expression(filter).kind else {
        return None;
    };
    let [(binder, domain)] = binders.as_slice() else {
        return None;
    };
    if crate::check::visits_in_another_order(&model.expression(*domain).ty) {
        return None;
    }
    let (binder, domain, predicate) = (*binder, *domain, *predicate);
    let ty = model.expression(id).ty.clone();
    let domain_source = model.expression(domain).origin.clone();
    let set = builder.node(domain).value();
    let predicate = builder.node(predicate).boolean();
    let source = source.clone();
    let value = guarded(
        move |e, s, b, c| {
            let set = set(e, s, b, c)?;
            let set = *e.set_value(&set, &domain_source)?;
            let saved = b[binder.0];
            let mut chosen = Ok(None);
            for item in set.iter().copied() {
                e.poll_work()?;
                b[binder.0] = Some(item);
                match predicate(e, s, b, c) {
                    Ok(false) => {}
                    Ok(true) => {
                        chosen = Ok(Some(item));
                        break;
                    }
                    Err(error) => {
                        chosen = Err(error);
                        break;
                    }
                }
            }
            b[binder.0] = saved;
            chosen?.ok_or_else(|| RuntimeError {
                stop: None,
                message: "pick has no element to choose (empty set)".into(),
                source: source.clone(),
            })
        },
        false,
    );
    Some(typed(&ty, value))
}
