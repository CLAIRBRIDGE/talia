use super::*;

impl<'a> Explorer<'a> {
    pub(super) fn list_builtin(
        &self,
        builtin: Builtin,
        arguments: &[ExprId],
        values: Arguments<'a>,
        state: Option<&State<'a>>,
        environment: &mut Environment<'a>,
        cache: &mut EvalCache<'a>,
        source: &Span,
    ) -> Result<Value<'a>, RuntimeError> {
        let error = |message: &str| RuntimeError {
            stop: None,
            message: message.into(),
            source: source.clone(),
        };
        match builtin {
            Builtin::ListEmpty | Builtin::ListOf => {
                Ok(Value::List(self.arena.values(values.into_vec())))
            }
            Builtin::ListAppend => {
                let Value::List(mut list) = values[0] else {
                    unreachable!()
                };
                list = super::scratch::with_values(|items| {
                    items.extend_from_slice(&list);
                    items.push(values[1]);
                    self.arena.values_from_slice(items)
                });
                Ok(Value::List(list))
            }
            Builtin::ListConcat => {
                let Value::List(mut left) = values[0] else {
                    unreachable!()
                };
                let Value::List(right) = &values[1] else {
                    unreachable!()
                };
                left = super::scratch::with_values(|items| {
                    items.extend_from_slice(&left);
                    items.extend_from_slice(right);
                    self.arena.values_from_slice(items)
                });
                Ok(Value::List(left))
            }
            Builtin::ListFirst => {
                let Value::List(list) = &values[0] else {
                    unreachable!()
                };
                list.first()
                    .cloned()
                    .ok_or_else(|| error("list.first requires a non-empty list"))
            }
            Builtin::ListRest => {
                let Value::List(list) = &values[0] else {
                    unreachable!()
                };
                if list.is_empty() {
                    Err(error("list.rest requires a non-empty list"))
                } else {
                    Ok(Value::List(self.arena.values_from_slice(&list[1..])))
                }
            }
            Builtin::ListLength => {
                let Value::List(list) = &values[0] else {
                    unreachable!()
                };
                let length = i64::try_from(list.len()).map_err(|_| error(NATIVE_INTEGER_LIMIT))?;
                Ok(self.integer(length, source))
            }
            Builtin::ListIsEmpty => {
                let Value::List(list) = &values[0] else {
                    unreachable!()
                };
                Ok(Value::Bool(list.is_empty()))
            }
            Builtin::ListContains => {
                let Value::List(list) = &values[0] else {
                    unreachable!()
                };
                Ok(Value::Bool(list.contains(&values[1])))
            }
            Builtin::ListFilter => {
                let Value::List(elements) = &values[0] else {
                    unreachable!("typed list filter")
                };
                super::scratch::with_values(|result| {
                    for element in elements.iter() {
                        self.poll_work()?;
                        let keep = self.apply_function_value(
                            &values[1],
                            [*element],
                            state,
                            environment,
                            cache,
                            source,
                        )?;
                        let Value::Bool(keep) = keep else {
                            unreachable!("typed list filter predicate")
                        };
                        if keep {
                            result.push(*element);
                        }
                    }
                    Ok(Value::List(self.arena.values_from_slice(result)))
                })
            }
            Builtin::ListMap => {
                let Value::List(elements) = &values[0] else {
                    unreachable!("typed list map")
                };
                super::scratch::with_values(|result| {
                    for element in elements.iter() {
                        self.poll_work()?;
                        result.push(self.apply_function_value(
                            &values[1],
                            [*element],
                            state,
                            environment,
                            cache,
                            source,
                        )?);
                    }
                    Ok(Value::List(self.arena.values_from_slice(result)))
                })
            }
            Builtin::ListIsPrefix | Builtin::ListIsStrictPrefix => {
                let (Value::List(prefix), Value::List(list)) = (&values[0], &values[1]) else {
                    unreachable!("typed list prefix")
                };
                let is_prefix = prefix.len() <= list.len() && list.starts_with(prefix);
                Ok(Value::Bool(
                    is_prefix && (builtin == Builtin::ListIsPrefix || prefix.len() < list.len()),
                ))
            }
            Builtin::ListRemoveAt => {
                let Value::List(list) = &values[0] else {
                    unreachable!("typed list remove_at")
                };
                let Value::Int(index) = values[1] else {
                    unreachable!("typed list remove_at index")
                };
                let index = usize::try_from(index)
                    .ok()
                    .filter(|index| *index < list.len())
                    .ok_or_else(|| error("list.remove_at index is out of range"))?;
                Ok(Value::List(super::scratch::with_values(|result| {
                    result.extend_from_slice(&list[..index]);
                    result.extend_from_slice(&list[index + 1..]);
                    self.arena.values_from_slice(result)
                })))
            }
            Builtin::ListRemoveAll => {
                let Value::List(list) = &values[0] else {
                    unreachable!("typed list remove_all")
                };
                Ok(Value::List(super::scratch::with_values(|result| {
                    result.extend(list.iter().filter(|value| *value != &values[1]).cloned());
                    self.arena.values_from_slice(result)
                })))
            }
            Builtin::ListLongestCommonPrefix => {
                let lists = self.set_value(&values[0], source)?;
                let mut lists = lists.iter();
                let Some(Value::List(first)) = lists.next() else {
                    return Err(error("list.longest_common_prefix requires a non-empty set"));
                };
                let mut prefix = first.to_vec();
                for value in lists {
                    self.poll_work()?;
                    let Value::List(list) = value else {
                        unreachable!("typed longest_common_prefix set")
                    };
                    let length = prefix
                        .iter()
                        .zip(list.iter())
                        .take_while(|(left, right)| left == right)
                        .count();
                    prefix.truncate(length);
                }
                Ok(Value::List(self.arena.values(prefix)))
            }
            Builtin::ListToSet => {
                let Value::List(list) = &values[0] else {
                    unreachable!("typed list to_set")
                };
                Ok(Value::Set(ValueSet::new(self.arena, list.iter().copied())))
            }
            Builtin::ListIndexOf => {
                let Value::List(list) = &values[0] else {
                    unreachable!("typed list index_of")
                };
                let index = list
                    .iter()
                    .position(|value| value == &values[1])
                    .ok_or_else(|| error("list.index_of element is absent"))?;
                let index = i64::try_from(index).map_err(|_| error(NATIVE_INTEGER_LIMIT))?;
                Ok(self.integer(index, source))
            }
            Builtin::ListRotate => {
                let Value::List(list) = &values[0] else {
                    unreachable!("typed list rotate")
                };
                let Value::Int(offset) = values[1] else {
                    unreachable!("typed list rotate offset")
                };
                if list.is_empty() {
                    return Ok(Value::List(*list));
                }
                let length = i64::try_from(list.len()).map_err(|_| error(NATIVE_INTEGER_LIMIT))?;
                let offset = offset.rem_euclid(length) as usize;
                Ok(Value::List(super::scratch::with_values(|result| {
                    result.extend_from_slice(&list[offset..]);
                    result.extend_from_slice(&list[..offset]);
                    self.arena.values_from_slice(result)
                })))
            }
            Builtin::ListRotations => {
                let Value::List(list) = &values[0] else {
                    unreachable!("typed list rotations")
                };
                let mut rotations = BTreeSet::new();
                for offset in 0..list.len() {
                    self.poll_work()?;
                    let mut rotated = Vec::with_capacity(list.len());
                    rotated.extend_from_slice(&list[offset..]);
                    rotated.extend_from_slice(&list[..offset]);
                    let offset = i64::try_from(offset).map_err(|_| error(NATIVE_INTEGER_LIMIT))?;
                    rotations.insert(Value::Tuple(self.arena.values(vec![
                        Value::Int(offset),
                        Value::List(self.arena.values(rotated)),
                    ])));
                }
                Ok(Value::Set(ValueSet::new(self.arena, rotations)))
            }
            Builtin::ListLexLeq => {
                let (Value::List(left), Value::List(right)) = (&values[0], &values[1]) else {
                    unreachable!("typed list lex_leq")
                };
                let result = left
                    .iter()
                    .zip(right.iter())
                    .find_map(|(left, right)| match (left, right) {
                        (Value::Int(left), Value::Int(right)) if left != right => {
                            Some(left < right)
                        }
                        (Value::Int(_), Value::Int(_)) => None,
                        _ => unreachable!("typed integer lex_leq lists"),
                    })
                    .unwrap_or(left.len() <= right.len());
                Ok(Value::Bool(result))
            }
            Builtin::ListPermutations => {
                fn visit<'a>(
                    explorer: &Explorer<'a>,
                    remaining: &mut Vec<Value<'a>>,
                    prefix: &mut Vec<Value<'a>>,
                    output: &mut BTreeSet<Value<'a>>,
                ) -> Result<(), RuntimeError> {
                    explorer.poll_work()?;
                    if remaining.is_empty() {
                        output.insert(Value::List(explorer.arena.values(prefix.clone())));
                        return Ok(());
                    }
                    for index in 0..remaining.len() {
                        let value = remaining.remove(index);
                        prefix.push(value);
                        crate::stack::maybe_grow(|| visit(explorer, remaining, prefix, output))?;
                        prefix.pop();
                        remaining.insert(index, value);
                    }
                    Ok(())
                }
                let set = self.set_value(&values[0], source)?;
                let mut output = BTreeSet::new();
                visit(
                    self,
                    &mut set.iter().cloned().collect(),
                    &mut Vec::new(),
                    &mut output,
                )?;
                Ok(Value::Set(ValueSet::new(self.arena, output)))
            }
            Builtin::ListBounded => {
                let elements = self
                    .set_value(&values[0], source)?
                    .iter()
                    .cloned()
                    .collect::<Vec<_>>();
                let Value::Int(bound) = values[1] else {
                    unreachable!("typed list.bounded length")
                };
                let bound = usize::try_from(bound)
                    .map_err(|_| error("list.bounded length must be nonnegative"))?;
                let mut result = BTreeSet::new();
                let empty = Value::List(self.arena.values(Vec::new()));
                result.insert(empty);
                let mut frontier = vec![empty];
                for _ in 0..bound {
                    self.poll_work()?;
                    let capacity = frontier
                        .len()
                        .checked_mul(elements.len())
                        .ok_or_else(|| error("list.bounded result is too large"))?;
                    let mut next = Vec::with_capacity(capacity);
                    for prefix in &frontier {
                        self.poll_work()?;
                        let Value::List(prefix) = prefix else {
                            unreachable!("bounded-list frontier")
                        };
                        for element in &elements {
                            self.poll_work()?;
                            let mut value = prefix.to_vec();
                            value.push(*element);
                            let value = Value::List(self.arena.values(value));
                            result.insert(value);
                            next.push(value);
                        }
                    }
                    frontier = next;
                }
                Ok(Value::Set(ValueSet::new(self.arena, result)))
            }
            Builtin::ListMax | Builtin::ListMin => {
                let ValueType::List(element) = &self.model.expression(arguments[0]).ty else {
                    unreachable!("typed ordered list")
                };
                let Value::List(list) = &values[0] else {
                    unreachable!("typed ordered list value")
                };
                let selected = if builtin == Builtin::ListMax {
                    list.iter()
                        .max_by(|left, right| self.value_order(element, left, right))
                } else {
                    list.iter()
                        .min_by(|left, right| self.value_order(element, left, right))
                };
                selected.cloned().ok_or_else(|| {
                    error(if builtin == Builtin::ListMax {
                        "list.max requires a non-empty list"
                    } else {
                        "list.min requires a non-empty list"
                    })
                })
            }
            Builtin::ListIndex => {
                let Value::List(list) = &values[0] else {
                    unreachable!()
                };
                let Value::Int(index) = values[1] else {
                    unreachable!()
                };
                let index = usize::try_from(index)
                    .ok()
                    .filter(|index| *index < list.len())
                    .ok_or_else(|| error("list index is out of range"))?;
                Ok(list[index])
            }
            Builtin::ListSlice => {
                let Value::List(list) = &values[0] else {
                    unreachable!()
                };
                let (Value::Int(start), Value::Int(stop)) = (&values[1], &values[2]) else {
                    unreachable!()
                };
                let length = i64::try_from(list.len()).map_err(|_| error(NATIVE_INTEGER_LIMIT))?;
                let normalize = |bound: i64| {
                    if bound < 0 {
                        length.saturating_add(bound).clamp(0, length)
                    } else {
                        bound.min(length)
                    }
                };
                let start = normalize(*start) as usize;
                let stop = normalize(*stop) as usize;
                let slice: &[Value<'a>] = if stop <= start {
                    &[]
                } else {
                    &list[start..stop]
                };
                Ok(Value::List(self.arena.values_from_slice(slice)))
            }
            _ => unreachable!("list builtin dispatcher"),
        }
    }
}
