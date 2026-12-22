use super::*;

impl<'a> Analyzer<'a> {
    pub(super) fn set_size(
        &mut self,
        id: ExprId,
        env: &Env,
        states: &BTreeMap<SymbolId, usize>,
    ) -> Result<usize, String> {
        let key = self.analysis_key(id, env, states);
        if let Some(result) = self.set_cache.get(&key) {
            return result.clone();
        }
        let result = self.set_size_uncached(id, env, states);
        if self.call_stack == key.3 {
            self.set_cache.insert(key, result.clone());
        }
        result
    }

    fn set_size_uncached(
        &mut self,
        id: ExprId,
        env: &Env,
        states: &BTreeMap<SymbolId, usize>,
    ) -> Result<usize, String> {
        let expression = self.model.expression(id);
        match &expression.kind {
            ExprKind::Name(symbol) => {
                if let Some(DefinitionKind::Value(value)) = self.definitions[symbol.0] {
                    self.set_size(*value, env, states)
                } else if let Some(size) = self.model.scenario_set_max.get(symbol) {
                    Ok(*size)
                } else {
                    let refinement = match self.model.refinements.get(symbol) {
                        Some(Refinement::Set(element)) => Some(element.as_ref()),
                        _ => None,
                    };
                    self.type_set_size(&expression.ty, refinement)
                }
            }
            ExprKind::Builtin(Builtin::SetEmpty, _) => Ok(0),
            ExprKind::Builtin(Builtin::SetOf, values) => Ok(values.len()),
            ExprKind::Builtin(Builtin::SetInsert, values) => self
                .set_size(values[0], env, states)?
                .checked_add(1)
                .ok_or_else(|| "set size overflows the supported host size".into()),
            ExprKind::Builtin(Builtin::SetUnion, values) => self
                .set_size(values[0], env, states)?
                .checked_add(self.set_size(values[1], env, states)?)
                .ok_or_else(|| "set union size overflows the supported host size".into()),
            ExprKind::Builtin(
                Builtin::SetIntersect | Builtin::SetDifference | Builtin::SetRemove,
                values,
            ) => self.set_size(values[0], env, states),
            ExprKind::Builtin(Builtin::ListToSet, values) => {
                self.list_bound(values[0], env, states)
            }
            ExprKind::Builtin(Builtin::SetSubsets, values) => 2usize
                .checked_pow(
                    self.set_size(values[0], env, states)?
                        .try_into()
                        .map_err(|_| "set is too large to bound its subsets".to_string())?,
                )
                .ok_or_else(|| "set of subsets is too large to bound".into()),
            ExprKind::Builtin(Builtin::ListRotations, values) => {
                self.list_bound(values[0], env, states)
            }
            ExprKind::SetFilter { binders, .. } | ExprKind::SetMap { binders, .. } => {
                binders.iter().try_fold(1usize, |size, (_, domain)| {
                    size.checked_mul(self.set_size(*domain, env, states)?)
                        .ok_or_else(|| {
                            "set comprehension size overflows the supported host size".into()
                        })
                })
            }
            ExprKind::Binary(Binary::Range, low, high) => {
                let low = self
                    .integer_lower(*low, env, states)
                    .ok_or_else(|| "range lower bound is not fixed".to_string())?;
                let high = self
                    .integer_upper(*high, env, states)
                    .ok_or_else(|| "range upper bound is not fixed".to_string())?;
                usize::try_from(high.saturating_sub(low).saturating_add(1).max(0))
                    .map_err(|_| "range size is too large".into())
            }
            ExprKind::Builtin(Builtin::Range, values) if values.len() == 2 => {
                let low = self
                    .integer_lower(values[0], env, states)
                    .ok_or_else(|| "range lower bound is not fixed".to_string())?;
                let high = self
                    .integer_upper(values[1], env, states)
                    .ok_or_else(|| "range upper bound is not fixed".to_string())?;
                usize::try_from(high.saturating_sub(low).saturating_add(1).max(0))
                    .map_err(|_| "range size is too large".into())
            }
            _ => self.type_set_size(&expression.ty, None),
        }
    }

    pub(super) fn type_set_size(
        &self,
        ty: &ValueType,
        refinement: Option<&Refinement>,
    ) -> Result<usize, String> {
        let ValueType::Set(element) = ty else {
            return Err("expected a set while computing a list length".into());
        };
        finite_type_size(self.model, element, refinement).ok_or_else(|| {
            format!(
                "the set's element type {} has no finite size fixed by the model",
                self.model.show_type(element)
            )
        })
    }

    pub(super) fn collection_list_element_bound(
        &mut self,
        id: ExprId,
        env: &Env,
        states: &BTreeMap<SymbolId, usize>,
    ) -> Result<usize, String> {
        match &self.model.expression(id).ty {
            ValueType::Set(_) => self.set_list_element_bound(id, env, states),
            ValueType::List(_) => match &self.model.expression(id).kind {
                ExprKind::Builtin(Builtin::ListEmpty | Builtin::ListOf, values) => values
                    .iter()
                    .map(|value| self.list_bound(*value, env, states))
                    .collect::<Result<Vec<_>, _>>()
                    .map(|bounds| bounds.into_iter().max().unwrap_or(0)),
                ExprKind::Builtin(Builtin::ListConcat, values) => Ok(self
                    .collection_list_element_bound(values[0], env, states)?
                    .max(self.collection_list_element_bound(values[1], env, states)?)),
                ExprKind::Builtin(Builtin::ListFilter, values) => {
                    self.collection_list_element_bound(values[0], env, states)
                }
                ExprKind::Name(symbol) => match self.definitions[symbol.0] {
                    Some(DefinitionKind::Value(value)) => {
                        self.collection_list_element_bound(*value, env, states)
                    }
                    _ => self.nested_bound(id, env, states).map_err(|reason| {
                        format!(
                            "list '{}' does not fix its list elements' maximum length: {reason}",
                            self.model.symbol(*symbol).source_name
                        )
                    }),
                },
                _ => self.nested_bound(id, env, states).map_err(|reason| {
                    format!("the list does not enumerate or bound its list elements: {reason}")
                }),
            },
            _ => Err("the binder domain does not contain lists".into()),
        }
    }

    pub(super) fn set_list_element_bound(
        &mut self,
        id: ExprId,
        env: &Env,
        states: &BTreeMap<SymbolId, usize>,
    ) -> Result<usize, String> {
        match &self.model.expression(id).kind {
            ExprKind::Builtin(Builtin::SetOf, values) => Ok(values
                .iter()
                .map(|value| self.list_bound(*value, env, states))
                .collect::<Result<Vec<_>, _>>()?
                .into_iter()
                .max()
                .unwrap_or(0)),
            ExprKind::Builtin(Builtin::ListBounded, values) => {
                let value = self
                    .integer_upper(values[1], env, states)
                    .ok_or_else(|| "list.bounded maximum is not fixed".to_string())?;
                usize::try_from(value)
                    .map_err(|_| "list.bounded maximum is negative or too large".into())
            }
            ExprKind::Name(symbol) => match self.definitions[symbol.0] {
                Some(DefinitionKind::Value(value)) => {
                    self.set_list_element_bound(*value, env, states)
                }
                _ if self.model.scenario_set_max.contains_key(symbol) => {
                    Ok(self.model.scenario_list_capacity)
                }
                _ => self.nested_bound(id, env, states).map_err(|reason| {
                    format!(
                        "set '{}' does not fix its lists' maximum length: {reason}",
                        self.model.symbol(*symbol).source_name
                    )
                }),
            },
            _ => self.nested_bound(id, env, states).map_err(|reason| {
                format!("the set does not enumerate or bound its list elements: {reason}")
            }),
        }
    }
}
