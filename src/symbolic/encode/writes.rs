use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn writes(
        &mut self,
        updates: &core::Updates,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Vec<Term>, String> {
        let mut result = self
            .model
            .states
            .iter()
            .map(|state| Term {
                text: state_name(*state, depth),
                ty: self.model.symbol(*state).ty.clone().unwrap(),
            })
            .collect::<Vec<_>>();
        let mut ranges = HashMap::new();
        for range in &self.model.ranges {
            ranges.entry(range.symbol).or_insert(range);
        }
        for write in &updates.writes {
            let mut store_keys = None;
            match write {
                Write::Keep(_) => {}
                Write::Set { state, value, .. } => {
                    let value = if self.fixed_domains[state.0].is_some() {
                        let (term, keys) =
                            self.expr_with_store_keys(*value, depth, environment, active)?;
                        store_keys = keys;
                        term
                    } else {
                        self.expr(*value, depth, environment, active)?
                    };
                    result[self.state_indices[state.0].unwrap()] = value;
                }
                Write::Uniform {
                    state,
                    binder,
                    domain,
                    value,
                } => {
                    let items = self.domain(*domain, depth, environment, active)?;
                    let mut fact = (self.finite_nested_keys
                        && key_slots::nested_map(self.model.symbol(*state).ty.as_ref().unwrap()))
                    .then(key_slots::KeySlots::default);
                    let ValueType::Map(key, value_type) =
                        self.model.symbol(*state).ty.as_ref().unwrap()
                    else {
                        unreachable!()
                    };
                    if let Some(fact) = &mut fact {
                        fact.empty_row_slots(items.iter().map(|item| item.value.text.as_str()));
                    }
                    let mut array = format!(
                        "((as const (Array {} {})) {})",
                        self.cached_sort(key)?,
                        self.cached_sort(value_type)?,
                        self.cached_default(value_type)?
                    );
                    let mut domain_array =
                        format!("((as const (Array {} Bool)) false)", self.cached_sort(key)?);
                    let mut size_terms = Vec::new();
                    let saved = environment[binder.0].clone();
                    for item in items {
                        environment[binder.0] = Some(item.value.clone());
                        let item_active = and(&[active.into(), item.condition.clone()]);
                        let value = self.expr(*value, depth, environment, &item_active)?;
                        if let Some(fact) = &mut fact {
                            fact.write(
                                &[&item.value.text],
                                self.slots_for(&value.text),
                                false,
                                &item.condition,
                            );
                        }
                        array = conditional_store(
                            &array,
                            &item.value.text,
                            &value.text,
                            &item.condition,
                        );
                        domain_array = conditional_store(
                            &domain_array,
                            &item.value.text,
                            "true",
                            &item.condition,
                        );
                        size_terms.push((item.value.text.clone(), item.condition.clone()));
                    }
                    environment[binder.0] = saved;
                    let first =
                        self.first_items(&format!("write_{}_{depth}", state.0), key, &size_terms)?;
                    store_keys = Some(size_terms.into_iter().map(|(key, _)| key).collect());
                    result[self.state_indices[state.0].unwrap()] = Term {
                        text: format!(
                            "({} {array} {domain_array} {})",
                            map_constructor(key, value_type),
                            first.wrap(&first.count())
                        ),
                        ty: self.model.symbol(*state).ty.clone().unwrap(),
                    };
                    self.remember_slots(&result[self.state_indices[state.0].unwrap()].text, fact);
                }
                Write::Entries {
                    state,
                    fixed,
                    entries,
                } => {
                    let index = self.state_indices[state.0].unwrap();
                    let mut map = result[index].clone();
                    if self.constructed_frames.contains(&depth)
                        && self.constructed_fixed_state(*state)
                        && map.text == state_name(*state, depth)
                    {
                        store_keys = Some(self.fixed_key_terms(*state)?);
                    }
                    let mut fact = if self.finite_nested_keys && key_slots::nested_map(&map.ty) {
                        self.slots_for(&map.text).cloned()
                    } else {
                        None
                    };
                    let incoming = map.clone();
                    let ValueType::Map(key_ty, value_ty) = &map.ty else {
                        unreachable!()
                    };
                    let outer_domain =
                        format!("({} {})", map_domain_selector(key_ty, value_ty), map.text);
                    let mut paths: Vec<(Vec<Term>, String, Span)> = Vec::new();
                    for entry in entries {
                        let guard = if let Some(guard) = entry.guard {
                            self.expr(guard, depth, environment, active)?.text
                        } else {
                            "true".into()
                        };
                        let entry_active = and(&[active.into(), guard.clone()]);
                        let keys = entry
                            .keys
                            .iter()
                            .map(|key| self.expr(*key, depth, environment, &entry_active))
                            .collect::<Result<Vec<_>, _>>()?;
                        if *fixed {
                            self.errors.push(ErrorSite {
                                condition: and(&[
                                    entry_active.clone(),
                                    format!("(not (select {outer_domain} {}))", keys[0].text),
                                ]),
                                span: entry.origin.clone(),
                                message: "indexed update is outside the fixed domain".into(),
                            });
                        } else if let Some(cover) = &mut store_keys {
                            cover.push(keys[0].text.clone());
                        }
                        let mut source = incoming.clone();
                        for key in keys.iter().take(keys.len() - 1) {
                            let ValueType::Map(key_type, value_type) = &source.ty else {
                                unreachable!("checked nested map update")
                            };
                            let values = format!(
                                "({} {})",
                                map_values_selector(key_type, value_type),
                                source.text
                            );
                            let domain = format!(
                                "({} {})",
                                map_domain_selector(key_type, value_type),
                                source.text
                            );
                            self.errors.push(ErrorSite {
                                condition: and(&[
                                    entry_active.clone(),
                                    format!("(not (select {domain} {}))", key.text),
                                ]),
                                span: entry.origin.clone(),
                                message: "map lookup key is absent".into(),
                            });
                            source = Term {
                                text: format!("(select {values} {})", key.text),
                                ty: value_type.as_ref().clone(),
                            };
                        }
                        for (other, other_active, first) in &paths {
                            let equal = and(&other
                                .iter()
                                .zip(&keys)
                                .map(|(left, right)| format!("(= {} {})", left.text, right.text))
                                .collect::<Vec<_>>());
                            self.errors.push(ErrorSite {
                                condition: and(&[
                                    entry_active.clone(),
                                    other_active.clone(),
                                    equal,
                                ]),
                                span: entry.origin.clone(),
                                message: format!(
                                    "indexed update targets overlap; first write at {}:{}:{}",
                                    first.file, first.line, first.column
                                ),
                            });
                        }
                        paths.push((keys.clone(), entry_active.clone(), entry.origin.clone()));
                        let value = self.expr(entry.value, depth, environment, &entry_active)?;
                        if let Some(fact) = &mut fact {
                            let indices =
                                keys.iter().map(|key| key.text.as_str()).collect::<Vec<_>>();
                            fact.write(&indices, self.slots_for(&value.text), *fixed, &guard);
                        }
                        let mut operands =
                            keys.iter().map(|key| key.text.as_str()).collect::<Vec<_>>();
                        operands.extend([map.text.as_str(), value.text.as_str(), guard.as_str()]);
                        let previous = collection_name(&operands);
                        let original = std::mem::replace(&mut map.text, previous.clone());
                        let updated = symbolic_update_map(map.clone(), &keys, value, *fixed);
                        map = if entry.guard.is_some() {
                            Term {
                                text: format!("(ite {guard} {} {})", updated.text, map.text),
                                ty: map.ty.clone(),
                            }
                        } else {
                            updated
                        };
                        map.text = format!("(let (({previous} {original})) {})", map.text);
                    }
                    self.remember_slots(&map.text, fact);
                    result[index] = map;
                }
            }
            let state = match write {
                Write::Keep(_) => continue,
                Write::Set { state, .. }
                | Write::Uniform { state, .. }
                | Write::Entries { state, .. } => *state,
            };
            if self.fixed_domains[state.0].is_some() {
                let value = &result[self.state_indices[state.0].unwrap()];
                let valid = self.proposed_domain_predicate(
                    state,
                    &value.text,
                    depth,
                    store_keys.as_deref(),
                )?;
                self.errors.push(ErrorSite {
                    condition: and(&[active.into(), format!("(not {valid})")]),
                    span: self.model.symbol(state).origin.clone(),
                    message: format!(
                        "{} does not have its declared fixed key set",
                        self.model.symbol(state).source_name
                    ),
                });
            }
            if let Some(range) = ranges.get(&state) {
                let low = self.expr(range.low, depth, environment, active)?;
                let high = self.expr(range.high, depth, environment, active)?;
                let value = &result[self.state_indices[state.0].unwrap()];
                let valid = match &value.ty {
                    ValueType::Map(key, value_ty) => {
                        let Some(keys) = self.fixed_domains[state.0].as_ref() else {
                            return Err(located(
                                &range.origin,
                                "not supported on --engine symbolic yet: range-refined growable map",
                            ));
                        };
                        and(&keys
                            .iter()
                            .map(|item| {
                                let key_term = constant_term(item, self.model)?;
                                let selected = format!(
                                    "(select ({} {}) {key_term})",
                                    map_values_selector(key, value_ty),
                                    value.text
                                );
                                Ok(format!(
                                    "(and (<= {} {selected}) (<= {selected} {}))",
                                    low.text, high.text
                                ))
                            })
                            .collect::<Result<Vec<_>, String>>()?)
                    }
                    _ => format!(
                        "(and (<= {} {}) (<= {} {}))",
                        low.text, value.text, value.text, high.text
                    ),
                };
                self.errors.push(ErrorSite {
                    condition: and(&[active.into(), format!("(not {valid})")]),
                    span: range.origin.clone(),
                    message: format!(
                        "{} is outside its declared range",
                        self.model.symbol(state).source_name
                    ),
                });
            }
            let value = result[self.state_indices[state.0].unwrap()].clone();
            if matches!(
                value.ty,
                ValueType::Record(_)
                    | ValueType::Tuple(_)
                    | ValueType::Set(_)
                    | ValueType::List(_)
                    | ValueType::Map(_, _)
            ) {
                let refinement = self
                    .model
                    .refinements
                    .get(&state)
                    .cloned()
                    .unwrap_or_default();
                let valid = self.refinement_predicate(
                    &value.ty,
                    &refinement,
                    &value.text,
                    depth,
                    environment,
                    active,
                )?;
                {
                    let span = match (ranges.get(&state), write) {
                        (Some(range), _) => range.origin.clone(),
                        (None, Write::Set { value, .. } | Write::Uniform { value, .. }) => {
                            self.model.expression(*value).origin.clone()
                        }
                        (None, Write::Entries { entries, .. }) => {
                            self.model.expression(entries[0].value).origin.clone()
                        }
                        (None, Write::Keep(_)) => unreachable!("a kept state is not checked"),
                    };
                    self.errors.push(ErrorSite {
                        condition: and(&[active.into(), format!("(not {valid})")]),
                        span,
                        message: format!(
                            "{} is outside its declared range",
                            self.model.symbol(state).source_name
                        ),
                    });
                }
            }
        }
        if updates.phase == Phase::Initial && result.iter().any(|term| term.text.contains("@0")) {
            return Err(located(
                &updates.origin,
                "not supported on --engine symbolic yet: incomplete init write",
            ));
        }
        Ok(result)
    }
}
