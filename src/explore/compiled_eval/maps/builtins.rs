use super::*;

pub(super) fn owns_builtin(builtin: Builtin) -> bool {
    matches!(
        builtin,
        Builtin::MapInsert
            | Builtin::MapKeys
            | Builtin::MapContains
            | Builtin::MapSize
            | Builtin::MapSumOn
            | Builtin::MapToList
            | Builtin::MapEmpty
            | Builtin::MapInverse
            | Builtin::ListEmpty
            | Builtin::ListOf
            | Builtin::ListAppend
            | Builtin::ListConcat
            | Builtin::ListFirst
            | Builtin::ListRest
            | Builtin::ListLength
            | Builtin::ListIsEmpty
            | Builtin::ListContains
            | Builtin::ListFilter
            | Builtin::ListMap
            | Builtin::ListIsPrefix
            | Builtin::ListIsStrictPrefix
            | Builtin::ListRemoveAt
            | Builtin::ListRemoveAll
            | Builtin::ListLongestCommonPrefix
            | Builtin::ListToSet
            | Builtin::ListIndexOf
            | Builtin::ListRotate
            | Builtin::ListRotations
            | Builtin::ListLexLeq
            | Builtin::ListPermutations
            | Builtin::ListBounded
            | Builtin::ListMax
            | Builtin::ListMin
            | Builtin::ListIndex
            | Builtin::ListSlice
    )
}

pub(super) fn builtin_node<'a>(
    builder: &mut Builder<'_, 'a>,
    builtin: Builtin,
    arguments: Vec<ExprId>,
    source: Span,
) -> Thunk<'a, Value<'a>> {
    if builtin == Builtin::ListIndex {
        let base = builder.value_operand(arguments[0]);
        let key = builder.operand::<i64>(arguments[1]);
        return guarded(
            move |e, s, b, c| {
                let base = base.get(e, s, b, c)?;
                let key = key.get(e, s, b, c)?;
                let Value::List(list) = base else {
                    unreachable!()
                };
                usize::try_from(key)
                    .ok()
                    .and_then(|index| list.get(index))
                    .copied()
                    .ok_or_else(|| RuntimeError {
                        stop: None,
                        message: "list index is out of range".into(),
                        source: source.clone(),
                    })
            },
            false,
        );
    }
    if matches!(
        builtin,
        Builtin::MapContains
            | Builtin::MapSize
            | Builtin::MapSumOn
            | Builtin::ListContains
            | Builtin::ListLength
            | Builtin::ListIsEmpty
            | Builtin::ListFirst
    ) {
        let first = builder.read_operand(arguments[0]);
        let second = arguments.get(1).map(|id| builder.read_operand(*id));
        return guarded(
            move |e, s, b, c| {
                let first = first.get(e, s, b, c)?;
                let second = second.as_ref().map(|f| f.get(e, s, b, c)).transpose()?;
                let first = first.get(e, s, b);
                let second = second.as_ref().map(|v| v.get(e, s, b));
                let error = |message: &str| RuntimeError {
                    stop: None,
                    message: message.into(),
                    source: source.clone(),
                };
                let size = |len| {
                    i64::try_from(len)
                        .map(|n| e.integer(n, &source))
                        .map_err(|_| error(NATIVE_INTEGER_LIMIT))
                };
                match builtin {
                    Builtin::MapContains => Ok(Value::Bool(
                        e.map_value(first, &source)?.contains_key(second.unwrap()),
                    )),
                    Builtin::MapSize => size(e.map_value(first, &source)?.len()),
                    Builtin::MapSumOn => {
                        let map = e.map_value(first, &source)?;
                        let keys = second.unwrap();
                        let keys = e.set_value(keys, &source)?;
                        let mut total = 0_i64;
                        for key in keys.iter() {
                            e.poll_work()?;
                            let value = map
                                .get(key)
                                .ok_or_else(|| error("map lookup key is absent"))?;
                            let Value::Int(value) = value else {
                                unreachable!("typed map sum")
                            };
                            total = total
                                .checked_add(*value)
                                .ok_or_else(|| error(NATIVE_INTEGER_LIMIT))?;
                            e.integer_range.record(total, &source);
                        }
                        Ok(e.integer(total, &source))
                    }
                    _ => {
                        let Value::List(list) = first else {
                            unreachable!("typed list builtin")
                        };
                        match builtin {
                            Builtin::ListContains => {
                                Ok(Value::Bool(list.contains(second.unwrap())))
                            }
                            Builtin::ListLength => size(list.len()),
                            Builtin::ListIsEmpty => Ok(Value::Bool(list.is_empty())),
                            Builtin::ListFirst => list
                                .first()
                                .copied()
                                .ok_or_else(|| error("list.first requires a non-empty list")),
                            _ => unreachable!(),
                        }
                    }
                }
            },
            false,
        );
    }
    let nodes: Vec<_> = arguments.iter().map(|id| builder.node(*id)).collect();
    guarded(
        move |e, s, b, c| {
            let values = nodes
                .iter()
                .map(|node| node.eval(e, s, b, c))
                .collect::<Result<Arguments<'a>, _>>()?;
            let error = |message: &str| RuntimeError {
                stop: None,
                message: message.into(),
                source: source.clone(),
            };
            match builtin {
                Builtin::MapInsert => {
                    let Value::Map(mut map) = values[0] else {
                        unreachable!()
                    };
                    map.insert(values[1], values[2]);
                    Ok(Value::Map(map))
                }
                Builtin::MapKeys => Ok(Value::Set(e.map_value(&values[0], &source)?.key_set())),
                Builtin::MapEmpty => Ok(Value::Map(ValueMap::empty(e.arena))),
                Builtin::MapInverse => {
                    let map = e.map_value(&values[0], &source)?;
                    let mut pairs = map
                        .iter()
                        .map(|(key, value)| (*key, *value))
                        .collect::<Vec<_>>();
                    pairs.sort_by_cached_key(|(key, _)| e.order_key(*key, &mut c.ordering));
                    Ok(Value::Map(
                        pairs
                            .into_iter()
                            .rev()
                            .map(|(key, value)| (value, key))
                            .collect_map(e.arena),
                    ))
                }
                Builtin::MapToList => {
                    let map = e.map_value(&values[0], &source)?;
                    let Value::Int(length) = values[1] else {
                        unreachable!()
                    };
                    let length = usize::try_from(length)
                        .map_err(|_| error("functions.to_list length must be nonnegative"))?;
                    let mut list = Vec::with_capacity(length);
                    for index in 0..length {
                        e.poll_work()?;
                        let index =
                            i64::try_from(index).map_err(|_| error(NATIVE_INTEGER_LIMIT))?;
                        list.push(
                            map.get(&Value::Int(index))
                                .copied()
                                .ok_or_else(|| error("map lookup key is absent"))?,
                        );
                    }
                    Ok(Value::List(e.arena.values(list)))
                }
                _ => e.list_builtin(builtin, &arguments, values, s, b, c, &source),
            }
        },
        matches!(builtin, Builtin::ListFilter | Builtin::ListMap),
    )
}
