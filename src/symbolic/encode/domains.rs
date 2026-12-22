use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn domain(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Vec<DomainItem>, String> {
        let expression = self.model.expression(id);
        let quantifier_domain = std::mem::take(&mut self.quantifier_domain);
        match &expression.kind {
            ExprKind::Name(symbol) => {
                if let Some(source) = self.domain_sources[symbol.0]
                    && source != id
                {
                    self.quantifier_domain = quantifier_domain;
                    self.domain(source, depth, environment, active)
                } else {
                    match self.definitions[symbol.0] {
                        Some(DefinitionKind::Value(value)) => {
                            self.quantifier_domain = quantifier_domain;
                            self.domain(*value, depth, environment, active)
                        }
                        Some(DefinitionKind::Enum(variants)) => Ok(variants
                            .iter()
                            .map(|variant| DomainItem {
                                value: Term {
                                    text: enum_value(*symbol, variant),
                                    ty: ValueType::Enum(*symbol),
                                },
                                condition: "true".into(),
                            })
                            .collect()),
                        _ if let Some(Constant::Set(_, values)) = &self.scenario[symbol.0] => {
                            self.constant_domain_items(values)
                        }
                        _ => self.finite_set_domain(
                            id,
                            depth,
                            environment,
                            active,
                            quantifier_domain,
                        ),
                    }
                }
            }
            ExprKind::Binary(Binary::Range, left, right) => {
                let Some(start) = self.bound(*left, environment, active)? else {
                    return Ok(Vec::new());
                };
                let Some(end) = self.bound(*right, environment, active)? else {
                    return Ok(Vec::new());
                };
                if end.saturating_sub(start) > 10_000 {
                    return Err(located(
                        &expression.origin,
                        "not supported on --engine symbolic yet: finite range has more than 10001 values",
                    ));
                }
                Ok(if start <= end {
                    (start..=end)
                        .map(|value| DomainItem {
                            value: Term {
                                text: integer(value),
                                ty: ValueType::Int,
                            },
                            condition: "true".into(),
                        })
                        .collect()
                } else {
                    Vec::new()
                })
            }
            ExprKind::Builtin(Builtin::Range, arguments) => {
                let Some(start) = self.bound(arguments[0], environment, active)? else {
                    return Ok(Vec::new());
                };
                let Some(end) = self.bound(arguments[1], environment, active)? else {
                    return Ok(Vec::new());
                };
                Ok(if start <= end {
                    (start..=end)
                        .map(|value| DomainItem {
                            value: Term {
                                text: integer(value),
                                ty: ValueType::Int,
                            },
                            condition: "true".into(),
                        })
                        .collect()
                } else {
                    Vec::new()
                })
            }
            ExprKind::Builtin(Builtin::SetEmpty, _) => Ok(Vec::new()),
            ExprKind::Builtin(Builtin::SetOf, values) => values
                .iter()
                .map(|value| {
                    Ok(DomainItem {
                        value: self.expr(*value, depth, environment, active)?,
                        condition: "true".into(),
                    })
                })
                .collect(),
            ExprKind::Builtin(Builtin::ListBounded, arguments) => {
                let capacity = self
                    .constant_int(arguments[1], environment)
                    .ok()
                    .map(|bound| bound.max(0) as usize)
                    .unwrap_or(self.list_bound)
                    .min(self.list_bound);
                let (elements, bound, element, candidates) = self.bounded_list_inputs(
                    id,
                    arguments[0],
                    arguments[1],
                    depth,
                    environment,
                    active,
                )?;
                bounded_sequence_items(
                    &element,
                    &candidates,
                    &elements.text,
                    &bound.text,
                    self.model,
                    capacity,
                )
                .map_err(|error| located(&expression.origin, &error))
            }
            ExprKind::Builtin(Builtin::SetSubsets, arguments) => {
                self.subsets_domain(id, arguments[0], depth, environment, active)
            }
            ExprKind::Builtin(Builtin::ListToSet, arguments)
                if self.guarded_domains() && self.list_bound <= MAX_EXPANDED_BODY_COPIES =>
            {
                let list = self.expr(arguments[0], depth, environment, active)?;
                Ok(self.list_to_set_items(&list))
            }
            ExprKind::Builtin(Builtin::ListRotations, arguments)
                if self.guarded_domains() && self.list_bound <= MAX_EXPANDED_BODY_COPIES =>
            {
                let list = self.expr(arguments[0], depth, environment, active)?;
                self.list_rotation_items(&list)
            }
            ExprKind::Builtin(Builtin::ListPermutations, arguments) if self.guarded_domains() => {
                let error_start = self.errors.len();
                let observation_start = self.observations.len();
                self.permutation_domain(id, arguments[0], depth, environment, active)
                    .or_else(|_| {
                        self.errors.truncate(error_start);
                        self.observations.truncate(observation_start);
                        self.finite_set_domain(id, depth, environment, active, false)
                    })
            }
            ExprKind::Builtin(Builtin::MapKeys, arguments)
                if self.guarded_domains()
                    && let Some(keys) = self.map_domain_keys(arguments[0], depth, environment)
                    && keys.len() <= MAX_EXPANDED_BODY_COPIES =>
            {
                let items = self.constant_domain_items(&keys)?;
                let set = self.expr(id, depth, environment, active)?;
                Ok(guard_set_members(
                    &set.text,
                    items.into_iter().map(|item| item.value),
                ))
            }
            ExprKind::SetFilter { binders, predicate } => {
                let mut result = Vec::new();
                self.filter_domain(
                    binders,
                    0,
                    *predicate,
                    &expression.ty,
                    depth,
                    environment,
                    active,
                    "true",
                    &mut Vec::new(),
                    &mut result,
                    None,
                )?;
                Ok(result)
            }
            ExprKind::SetMap {
                binders,
                value,
                predicate,
            } => {
                let mut result = Vec::new();
                self.set_map_domain(
                    binders,
                    0,
                    *value,
                    *predicate,
                    depth,
                    environment,
                    active,
                    "true",
                    &mut result,
                )
                .map_err(|error| {
                    if error.contains("a set whose element type is not finite") {
                        located(
                            &expression.origin,
                            "not supported on --engine symbolic yet: set image over a non-enumerable domain",
                        )
                    } else {
                        error
                    }
                })?;
                Ok(result)
            }
            _ if matches!(expression.ty, ValueType::Set(_)) => {
                if self.guarded_domains()
                    && let Ok(Constant::Set(_, values)) = self
                        .constant(id, &mut HashMap::new())
                        .map(|value| constant_with_type(value, &expression.ty))
                    && values.len() <= MAX_EXPANDED_BODY_COPIES
                {
                    return self.constant_domain_items(&values);
                }
                self.finite_set_domain(id, depth, environment, active, quantifier_domain)
            }
            _ => self.unsupported(id, "this finite domain"),
        }
    }

    fn constant_domain_items(&self, values: &[Constant]) -> Result<Vec<DomainItem>, String> {
        values
            .iter()
            .map(|value| {
                Ok(DomainItem {
                    value: Term {
                        text: constant_term(value, self.model)?,
                        ty: constant_type(value),
                    },
                    condition: "true".into(),
                })
            })
            .collect()
    }

    fn map_domain_keys(
        &self,
        id: ExprId,
        depth: usize,
        environment: &Environment,
    ) -> Option<Vec<Constant>> {
        let state = |symbol: SymbolId, depth| {
            if self
                .checked_state_depth
                .is_some_and(|checked| depth <= checked)
                || (self.constructed_frames.contains(&depth)
                    && self.constructed_fixed_state(symbol))
            {
                self.known_map_keys(id)
            } else {
                None
            }
        };
        match self.model.expression(id).kind {
            ExprKind::Name(symbol) if self.state_indices[symbol.0].is_some() => {
                state(symbol, depth)
            }
            ExprKind::Prime(symbol) => state(symbol, depth + 1),
            ExprKind::Name(symbol) if environment[symbol.0].is_none() => {
                let Some(DefinitionKind::Value(value)) = self.definitions[symbol.0] else {
                    return None;
                };
                self.map_domain_keys(*value, depth, environment)
            }
            ExprKind::After(value) => self.map_domain_keys(value, depth + 1, environment),
            ExprKind::MapUpdate {
                source,
                fixed: true,
                ..
            } => self.map_domain_keys(source, depth, environment),
            ExprKind::Map { .. } => self.known_map_keys(id),
            _ if let Ok(Constant::Map(_, _, entries)) = self.constant(id, &mut HashMap::new()) => {
                Some(entries.into_iter().map(|(key, _)| key).collect())
            }
            _ => self
                .authored_map_keys(id, MAX_FINITE_DOMAIN)
                .map(|keys| keys.keys),
        }
    }

    pub(super) fn whole_run_domain(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
    ) -> Result<Vec<DomainItem>, String> {
        let saved = std::mem::replace(&mut self.whole_run, true);
        let result = self.domain(id, depth, environment, "true");
        self.whole_run = saved;
        result
    }

    pub(super) fn subsets_domain(
        &mut self,
        id: ExprId,
        argument: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Vec<DomainItem>, String> {
        let expression = self.model.expression(id);
        let set = self.expr(argument, depth, environment, active)?;
        let ValueType::Set(element) = &set.ty else {
            unreachable!("typed subsets")
        };
        let elements = match self.domain(argument, depth, environment, active) {
            Ok(items) if items.len() <= 4 => {
                items.into_iter().map(|item| item.value).collect()
            }
            _ => self
                .finite_terms(element, &core::Refinement::None)?
                .filter(|values| values.len() <= 4)
                .ok_or_else(|| {
                    located(
                        &expression.origin,
                        "not supported on --engine symbolic yet: set.subsets requires an enumerable set or a small finite element domain",
                    )
                })?,
        };
        let mut subsets = Vec::new();
        for mask in 0..(1usize << elements.len()) {
            let included = elements
                .iter()
                .enumerate()
                .filter(|(index, _)| mask & (1usize << index) != 0)
                .map(|(_, value)| DomainItem {
                    value: value.clone(),
                    condition: "true".into(),
                })
                .collect::<Vec<_>>();
            let condition = and(&included
                .iter()
                .map(|item| format!("(select {} {})", set.text, item.value.text))
                .collect::<Vec<_>>());
            subsets.push(DomainItem {
                value: Term {
                    text: set_term(&set.ty, &included)?,
                    ty: set.ty.clone(),
                },
                condition,
            });
        }
        Ok(subsets)
    }

    pub(super) fn choice_domain(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<(Vec<DomainItem>, String), String> {
        match self.domain(id, depth, environment, active) {
            Ok(items) => {
                let conditions = items.iter().map(|item| item.condition.clone());
                let nonempty = or(&conditions.collect::<Vec<_>>());
                Ok((items, nonempty))
            }
            Err(error) => {
                let name = format!("choice_{}", self.next_fresh);
                let Some((element, condition)) =
                    self.symbolic_domain(id, &name, depth, environment, active)?
                else {
                    return Err(error);
                };
                self.next_fresh += 1;
                let sort = self.cached_sort(&element)?;
                let nonempty = format!("(exists (({name} {sort})) {condition})");
                self.pending.push((name.clone(), sort));
                let value = Term {
                    text: name,
                    ty: element,
                };
                Ok((vec![DomainItem { value, condition }], nonempty))
            }
        }
    }

    pub(super) fn symbolic_domain(
        &mut self,
        id: ExprId,
        name: &str,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Option<(ValueType, String)>, String> {
        let expression = self.model.expression(id);
        match &expression.kind {
            ExprKind::Binary(Binary::Range, low, high) => {
                let low = self.expr(*low, depth, environment, active)?;
                let high = self.expr(*high, depth, environment, active)?;
                Ok(Some((
                    ValueType::Int,
                    format!("(and (<= {} {name}) (<= {name} {}))", low.text, high.text),
                )))
            }
            ExprKind::Builtin(Builtin::Range, bounds) => {
                let low = self.expr(bounds[0], depth, environment, active)?;
                let high = self.expr(bounds[1], depth, environment, active)?;
                Ok(Some((
                    ValueType::Int,
                    format!("(and (<= {} {name}) (<= {name} {}))", low.text, high.text),
                )))
            }
            _ => {
                let ValueType::Set(element) = &expression.ty else {
                    return Ok(None);
                };
                let set = self.expr(id, depth, environment, active)?;
                Ok(Some((
                    (**element).clone(),
                    format!("(select {} {name})", set.text),
                )))
            }
        }
    }

    pub(super) fn finite_set_domain(
        &mut self,
        id: ExprId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
        quantifier_domain: bool,
    ) -> Result<Vec<DomainItem>, String> {
        let expression = self.model.expression(id);
        let ValueType::Set(element) = &expression.ty else {
            return self.unsupported(id, "this finite domain");
        };
        let candidates = match self.checked_set_element_refinement(id, depth) {
            Some(refinement) if self.guarded_domains() => {
                self.finite_terms(element, refinement).ok().flatten()
            }
            _ => None,
        };
        let limit = if quantifier_domain {
            self.candidate_limit()
        } else {
            MAX_FINITE_DOMAIN
        };
        let candidates = match candidates {
            Some(values) => Some(values),
            None => self.finite_terms(element, &core::Refinement::None)?,
        }
        .filter(|values| values.len() <= limit)
        .ok_or_else(|| {
            located(
                &expression.origin,
                "not supported on --engine symbolic yet: a set whose element type is not finite",
            )
        })?;
        let set = self.expr(id, depth, environment, active)?;
        Ok(guard_set_members(&set.text, candidates))
    }
}

fn guard_set_members(set: &str, values: impl IntoIterator<Item = Term>) -> Vec<DomainItem> {
    values
        .into_iter()
        .map(|value| DomainItem {
            condition: format!("(select {set} {})", value.text),
            value,
        })
        .collect()
}
