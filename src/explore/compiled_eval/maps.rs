use super::*;

mod builtins;
mod reads;
use builtins::{builtin_node, owns_builtin};
pub(super) use reads::read;

fn typed<'a>(ty: &ValueType, f: Thunk<'a, Value<'a>>) -> Node<'a> {
    match ty {
        ValueType::Int => Node::Int(Arc::new(move |e, s, b, c| f(e, s, b, c).map(i64::extract))),
        ValueType::Bool => Node::Bool(Arc::new(move |e, s, b, c| f(e, s, b, c).map(bool::extract))),
        _ => Node::Value(f),
    }
}

pub(super) fn build<'a>(builder: &mut Builder<'_, 'a>, id: ExprId) -> Option<Node<'a>> {
    let expression = builder.explorer.model.expression(id);
    let ty = expression.ty.clone();
    let source = expression.origin.clone();
    let f: Thunk<'a, Value<'a>> = match expression.kind.clone() {
        ExprKind::Tuple(values) => {
            let values: Vec<_> = values.into_iter().map(|id| builder.node(id)).collect();
            if builder.explorer.literal_values[id.0].is_some() {
                Arc::new(move |e, _, _, _| Ok(e.literal_values[id.0].unwrap()))
            } else {
                guarded(
                    move |e, s, b, c| {
                        let mut buffer = ValueBuf::new();
                        for v in values.iter() {
                            e.poll_work()?;
                            buffer.push(v.eval(e, s, b, c)?);
                        }
                        Ok(Value::Tuple(e.arena.values_from_slice(buffer.as_slice())))
                    },
                    false,
                )
            }
        }
        ExprKind::MapLiteral(entries) => {
            let entries: Vec<_> = entries
                .into_iter()
                .map(|(key, value)| {
                    let span = builder.explorer.model.expression(key).origin.clone();
                    (builder.node(key), builder.node(value), span)
                })
                .collect();
            guarded(
                move |e, s, b, c| {
                    let mut map = BTreeMap::new();
                    let mut keys = ValueBuf::new();
                    for (key, value, span) in &entries {
                        e.poll_work()?;
                        let key = key.eval(e, s, b, c)?;
                        if map.contains_key(&key) {
                            let first = keys.as_slice().iter().position(|k| *k == key).unwrap();
                            let first = &entries[first].2;
                            return Err(RuntimeError {
                                stop: None,
                                message: crate::check::repeated_key_message(
                                    &crate::artifact::diagnostic_text(&first.file),
                                    first.line,
                                    first.column,
                                ),
                                source: span.clone(),
                            });
                        }
                        keys.push(key);
                        let value = value.eval(e, s, b, c)?;
                        map.insert(key, value);
                    }
                    Ok(Value::Map(ValueMap::new(e.arena, map)))
                },
                false,
            )
        }
        ExprKind::MapUpdate {
            source,
            entries,
            fixed,
        } => {
            let source = builder.node(source);
            let entries: Vec<_> = entries
                .into_iter()
                .map(|(key, value)| {
                    let span = builder.explorer.model.expression(key).origin.clone();
                    (builder.node(key), builder.node(value), span)
                })
                .collect();
            guarded(
                move |e, s, b, c| {
                    let Value::Map(mut map) = source.eval(e, s, b, c)? else {
                        unreachable!("typed map update")
                    };
                    for (key, value, span) in &entries {
                        e.poll_work()?;
                        let key = key.eval(e, s, b, c)?;
                        if fixed && !map.contains_key(&key) {
                            return Err(RuntimeError {
                                stop: None,
                                message: "map update key is outside the fixed domain".into(),
                                source: span.clone(),
                            });
                        }
                        let value = value.eval(e, s, b, c)?;
                        map.insert(key, value);
                    }
                    Ok(Value::Map(map))
                },
                false,
            )
        }
        ExprKind::Map { binders, value } => {
            let binders: Vec<_> = binders
                .into_iter()
                .map(|(symbol, domain)| {
                    let span = builder.explorer.model.expression(domain).origin.clone();
                    (symbol, builder.node(domain), span)
                })
                .collect();
            let value = builder.node(value);
            guarded(
                move |e, s, b, c| {
                    if let [(binder, domain, span)] = binders.as_slice() {
                        let domain = domain.eval(e, s, b, c)?;
                        let domain = *e.set_value(&domain, span)?;
                        let arena: &'a ArenaStorage = e.arena;
                        if std::ptr::eq(domain.arena(), arena) {
                            let saved = b[binder.0];
                            let mut values = ValueBuf::new();
                            for item in domain.iter().copied() {
                                e.poll_work()?;
                                b[binder.0] = Some(item);
                                match value.eval(e, s, b, c) {
                                    Ok(v) => values.push(v),
                                    Err(error) => {
                                        b[binder.0] = saved;
                                        return Err(error);
                                    }
                                }
                            }
                            b[binder.0] = saved;
                            return Ok(Value::Map(ValueMap::from_key_set(
                                e.arena,
                                &domain,
                                values.as_slice(),
                            )));
                        }
                    }
                    let mut map = BTreeMap::new();
                    map_items(&binders, &value, e, s, b, c, &mut Vec::new(), &mut map)?;
                    Ok(Value::Map(ValueMap::new(e.arena, map)))
                },
                false,
            )
        }
        ExprKind::Record(fields)
        | ExprKind::Message {
            fields,
            constructor: _,
        } => {
            let ValueType::Record(owner) = ty else {
                unreachable!("typed record construction")
            };
            let constructor = match &builder.explorer.model.expression(id).kind {
                ExprKind::Message { constructor, .. } => Some(constructor.clone()),
                _ => None,
            };
            let fields: Vec<_> = fields
                .into_iter()
                .map(|(field, value)| {
                    let span = builder.explorer.model.expression(value).origin.clone();
                    (field, builder.node(value), span)
                })
                .collect();
            let model = builder.explorer.model;
            let record = &model.records[&owner];
            let (declared, refinements) = if let Some(constructor) = &constructor {
                (
                    &record.constructors[constructor],
                    &record.constructor_refinements[constructor],
                )
            } else {
                (&record.fields, &record.field_refinements)
            };
            let name = constructor.as_ref().and_then(|constructor| {
                builder
                    .explorer
                    .cached_strings
                    .get(constructor.as_str())
                    .copied()
            });
            guarded(
                move |e, s, b, c| {
                    let mut values = ValueBuf::new();
                    for ((field, node, span), ((_, ty), refinement)) in
                        fields.iter().zip(declared.iter().zip(refinements))
                    {
                        let value = node.eval(e, s, b, c)?;
                        e.check_refinement(ty, refinement, &value, s, b, span, field)?;
                        values.push(value);
                    }
                    if let Some(constructor) = &constructor {
                        Ok(Value::Message(
                            owner,
                            name.unwrap_or_else(|| e.intern_string(constructor)),
                            e.arena.values_from_slice(values.as_slice()),
                        ))
                    } else {
                        let values = values.as_slice();
                        let mut fields = ValueBuf::new();
                        for index in e.record_orders[owner.0].as_ref().unwrap() {
                            fields.push(values[*index]);
                        }
                        Ok(Value::Record(
                            owner,
                            e.arena.values_from_slice(fields.as_slice()),
                        ))
                    }
                },
                false,
            )
        }
        ExprKind::RecordUpdate { source, fields } => {
            let source = builder.node(source);
            let indices = builder.explorer.record_field_indices[id.0]
                .as_ref()
                .unwrap()
                .clone();
            let fields: Vec<_> = fields
                .into_iter()
                .zip(indices)
                .map(|((field, value), index)| {
                    let span = builder.explorer.model.expression(value).origin.clone();
                    (field, builder.node(value), span, index)
                })
                .collect();
            guarded(
                move |e, s, b, c| {
                    let Value::Record(owner, values) = source.eval(e, s, b, c)? else {
                        unreachable!("typed record copy")
                    };
                    let record = &e.model.records[&owner];
                    let mut updated = ValueBuf::new();
                    updated.extend_from_slice(&values);
                    for (field, node, span, index) in &fields {
                        let source_index = e.record_orders[owner.0].as_ref().unwrap()[*index];
                        let value = node.eval(e, s, b, c)?;
                        e.check_refinement(
                            &record.fields[source_index].1,
                            &record.field_refinements[source_index],
                            &value,
                            s,
                            b,
                            span,
                            field,
                        )?;
                        updated.as_mut_slice()[*index] = value;
                    }
                    Ok(Value::Record(
                        owner,
                        e.arena.values_from_slice(updated.as_slice()),
                    ))
                },
                false,
            )
        }
        ExprKind::Case { value, arms } => {
            let value = builder.node(value);
            let arms: Vec<_> = arms
                .into_iter()
                .map(|(pattern, body)| {
                    let slots: Option<Vec<_>> = match &pattern {
                        Pattern::Record {
                            owner,
                            constructor,
                            bindings,
                            ..
                        } if !builder.explorer.no_case_slots => {
                            let positions = builder
                                .explorer
                                .constructor_positions
                                .get(&(*owner, constructor.clone()));
                            bindings
                                .iter()
                                .map(|(field, symbol)| Some((*positions?.get(field)?, *symbol)))
                                .collect()
                        }
                        _ => None,
                    };
                    (pattern, slots, builder.node(body))
                })
                .collect();
            guarded(
                move |e, s, b, c| {
                    let value = value.eval(e, s, b, c)?;
                    for (pattern, slots, body) in &arms {
                        let matches = match pattern {
                            Pattern::Bool(expected) => value == Value::Bool(*expected),
                            Pattern::Enum { owner, variant } => {
                                value == Value::Enum(*owner, e.enum_index(*owner, variant))
                            }
                            Pattern::Record {
                                owner,
                                constructor,
                                bindings,
                                tagged,
                            } => {
                                let (matches, fields) = if *tagged {
                                    let Value::Message(actual_owner, actual_constructor, fields) =
                                        value
                                    else {
                                        unreachable!("typed message pattern")
                                    };
                                    (
                                        actual_owner == *owner
                                            && actual_constructor.as_str() == constructor.as_str(),
                                        fields,
                                    )
                                } else {
                                    let Value::Record(actual_owner, fields) = value else {
                                        unreachable!("typed record pattern")
                                    };
                                    (actual_owner == *owner, fields)
                                };
                                if matches {
                                    if let Some(slots) = slots {
                                        for (index, symbol) in slots {
                                            b[symbol.0] = Some(fields[*index]);
                                        }
                                    } else {
                                        for (field, symbol) in bindings {
                                            let index = e
                                                .constructor_positions
                                                .get(&(*owner, constructor.clone()))
                                                .and_then(|positions| positions.get(field))
                                                .ok_or_else(|| RuntimeError {
                                                    stop: None,
                                                    message: format!(
                                                        "case pattern field `{field}` has no constructor position"
                                                    ),
                                                    source: source.clone(),
                                                })?;
                                            b[symbol.0] = Some(fields[*index]);
                                        }
                                    }
                                }
                                matches
                            }
                            Pattern::Tuple { bindings } => {
                                let Value::Tuple(values) = value else {
                                    unreachable!("typed tuple pattern")
                                };
                                for (path, symbol) in bindings {
                                    let mut selected = values[path[0]];
                                    for position in &path[1..] {
                                        let Value::Tuple(values) = selected else {
                                            unreachable!("typed nested tuple pattern")
                                        };
                                        selected = values[*position];
                                    }
                                    b[symbol.0] = Some(selected);
                                }
                                true
                            }
                            Pattern::Otherwise => true,
                        };
                        if matches {
                            let result = body.eval(e, s, b, c);
                            match pattern {
                                Pattern::Record { bindings, .. } => {
                                    for (_, symbol) in bindings {
                                        b[symbol.0] = None;
                                    }
                                }
                                Pattern::Tuple { bindings } => {
                                    for (_, symbol) in bindings {
                                        b[symbol.0] = None;
                                    }
                                }
                                _ => {}
                            }
                            return result;
                        }
                    }
                    Err(RuntimeError {
                        stop: None,
                        message: "case has no matching arm".into(),
                        source: source.clone(),
                    })
                },
                false,
            )
        }
        ExprKind::Index(..) if matches!(ty, ValueType::Int | ValueType::Bool) => return None,
        ExprKind::Index(..) | ExprKind::Field(..) | ExprKind::Position(..) => {
            if let Some(path) = builder.integer_path(id) {
                let read: Thunk<'a, Value<'a>> = Arc::new(move |e, s, b, c| path.value(e, s, b, c));
                read
            } else {
                let read = builder.read(id);
                guarded(
                    move |e, s, b, c| read(e, s, b, c).map(|v| v.into_owned(e, s, b)),
                    false,
                )
            }
        }
        ExprKind::Builtin(builtin, arguments) if owns_builtin(builtin) => {
            if matches!(builtin, Builtin::ListEmpty | Builtin::ListOf)
                && builder.explorer.literal_values[id.0].is_some()
            {
                return Some(Node::Value(Arc::new(move |e, _, _, _| {
                    Ok(e.literal_values[id.0].unwrap())
                })));
            }
            return Some(typed(
                &ty,
                builtin_node(builder, builtin, arguments, source),
            ));
        }
        _ => return None,
    };
    Some(typed(&ty, f))
}

#[allow(clippy::too_many_arguments)]
fn map_items<'a>(
    binders: &[(SymbolId, Node<'a>, Span)],
    value: &Node<'a>,
    e: &Explorer<'a>,
    s: Option<&State<'a>>,
    b: &mut Environment<'a>,
    c: &mut EvalCache<'a>,
    selected: &mut Vec<Value<'a>>,
    output: &mut BTreeMap<Value<'a>, Value<'a>>,
) -> Result<(), RuntimeError> {
    let Some(((binder, domain, span), rest)) = binders.split_first() else {
        let key = e.comprehension_key(selected);
        output.insert(key, value.eval(e, s, b, c)?);
        return Ok(());
    };
    let domain = domain.eval(e, s, b, c)?;
    let domain = e.set_value(&domain, span)?;
    let saved = b[binder.0];
    for item in domain.iter().copied() {
        e.poll_work()?;
        b[binder.0] = Some(item);
        selected.push(item);
        crate::stack::maybe_grow(|| map_items(rest, value, e, s, b, c, selected, output))?;
        selected.pop();
    }
    b[binder.0] = saved;
    Ok(())
}
