use super::*;

impl<'a> Analyzer<'a> {
    pub(super) fn holds_lists(&self, state: SymbolId) -> bool {
        self.model
            .symbol(state)
            .ty
            .as_ref()
            .is_some_and(|ty| type_contains_list(self.model, ty, &mut BTreeSet::new()))
    }

    pub(super) fn has_nested_lists(&self, ty: Option<&ValueType>) -> bool {
        match ty {
            Some(ValueType::List(element)) => {
                type_contains_list(self.model, element, &mut BTreeSet::new())
            }
            Some(ty) => type_contains_list(self.model, ty, &mut BTreeSet::new()),
            None => false,
        }
    }

    pub(super) fn state_list_name(&self, state: SymbolId) -> String {
        let symbol = self.model.symbol(state);
        if matches!(symbol.ty, Some(ValueType::List(_))) {
            format!("state list '{}'", symbol.source_name)
        } else {
            format!("list nested in state '{}'", symbol.source_name)
        }
    }

    pub(super) fn bind_nested(
        &mut self,
        binder: SymbolId,
        domain: ExprId,
        env: &mut Env,
        states: &BTreeMap<SymbolId, usize>,
    ) {
        let ty = self.model.symbol(binder).ty.clone();
        if matches!(ty, Some(ValueType::List(_)))
            && !env.lists.contains_key(&binder)
            && let Ok(bound) = self.collection_list_element_bound(domain, env, states)
        {
            env.lists.insert(binder, bound);
        }
        if self.has_nested_lists(ty.as_ref())
            && let Ok(bound) = self.nested_bound(domain, env, states)
        {
            env.nested.insert(binder, bound);
        }
    }

    pub(super) fn nested_bound(
        &mut self,
        id: ExprId,
        env: &Env,
        states: &BTreeMap<SymbolId, usize>,
    ) -> Result<usize, String> {
        let key = self.analysis_key(id, env, states);
        if let Some(value) = self.nested_cache.get(&key) {
            return Ok(*value);
        }
        let result = self.nested_bound_uncached(id, env, states);
        if let Ok(value) = &result
            && self.call_stack == key.3
        {
            self.nested_cache.insert(key, *value);
        }
        result
    }

    pub(super) fn nested_bound_uncached(
        &mut self,
        id: ExprId,
        env: &Env,
        states: &BTreeMap<SymbolId, usize>,
    ) -> Result<usize, String> {
        let expression = self.model.expression(id).clone();
        if !type_contains_list(self.model, &expression.ty, &mut BTreeSet::new()) {
            return Ok(0);
        }
        let own = if matches!(expression.ty, ValueType::List(_)) {
            self.list_bound(id, env, states)?
        } else {
            0
        };
        if !self.has_nested_lists(Some(&expression.ty)) {
            return Ok(own);
        }
        let all = |this: &mut Self, values: &[ExprId], env: &Env| {
            values.iter().try_fold(0usize, |bound, value| {
                Ok::<_, String>(bound.max(this.nested_bound(*value, env, states)?))
            })
        };
        let inner = match expression.kind {
            ExprKind::Name(symbol) | ExprKind::Prime(symbol) => {
                if let Some(bound) = env.nested.get(&symbol).copied() {
                    bound
                } else if let Some(bound) = states.get(&symbol).copied() {
                    bound
                } else if let Some(bound) = self.model.scenario_nested_list_max.get(&symbol) {
                    *bound
                } else if let Some(DefinitionKind::Value(value)) = self.definitions[symbol.0] {
                    self.nested_bound(*value, env, states)?
                } else {
                    return Err(match self.model.symbol(symbol).kind {
                        SymbolKind::Parameter => format!(
                            "parameter '{}' has no fixed value in the model's scenarios",
                            self.model.symbol(symbol).source_name
                        ),
                        _ => format!(
                            "the model does not fix the longest list held by '{}'",
                            self.model.symbol(symbol).source_name
                        ),
                    });
                }
            }
            ExprKind::After(value)
            | ExprKind::Unary(_, value)
            | ExprKind::Field(value, _)
            | ExprKind::Position(value, _)
            | ExprKind::Index(value, _) => self.nested_bound(value, env, states)?,
            ExprKind::Binary(_, left, right) => all(self, &[left, right], env)?,
            ExprKind::Tuple(values) => all(self, &values, env)?,
            ExprKind::Record(fields) | ExprKind::Message { fields, .. } => {
                let values = fields.iter().map(|(_, value)| *value).collect::<Vec<_>>();
                all(self, &values, env)?
            }
            ExprKind::RecordUpdate { source, fields } => {
                let values = std::iter::once(source)
                    .chain(fields.iter().map(|(_, value)| *value))
                    .collect::<Vec<_>>();
                all(self, &values, env)?
            }
            ExprKind::MapLiteral(entries) => {
                let values = entries
                    .iter()
                    .flat_map(|(key, value)| [*key, *value])
                    .collect::<Vec<_>>();
                all(self, &values, env)?
            }
            ExprKind::MapUpdate {
                source, entries, ..
            } => {
                let values = std::iter::once(source)
                    .chain(entries.iter().flat_map(|(key, value)| [*key, *value]))
                    .collect::<Vec<_>>();
                all(self, &values, env)?
            }
            ExprKind::Case { arms, .. } => {
                let values = arms.iter().map(|(_, arm)| *arm).collect::<Vec<_>>();
                all(self, &values, env)?
            }
            ExprKind::Map { binders, value } => {
                let inner = self
                    .binder_env(&binders, env, states)
                    .map_err(|error| error.reason)?;
                let domains = binders
                    .iter()
                    .map(|(_, domain)| *domain)
                    .collect::<Vec<_>>();
                all(self, &domains, env)?.max(self.nested_bound(value, &inner, states)?)
            }
            ExprKind::SetFilter { binders, .. } => {
                let domains = binders
                    .iter()
                    .map(|(_, domain)| *domain)
                    .collect::<Vec<_>>();
                all(self, &domains, env)?
            }
            ExprKind::SetMap { binders, value, .. } => {
                let inner = self
                    .binder_env(&binders, env, states)
                    .map_err(|error| error.reason)?;
                self.nested_bound(value, &inner, states)?
            }
            ExprKind::Call(symbol, arguments) => {
                let Some(DefinitionKind::Function { parameters, body }) =
                    self.definitions[symbol.0]
                else {
                    return Err("its function body is not fixed by the model".into());
                };
                if !self.call_stack.insert(symbol) {
                    return Err(
                        "a recursive call that returns lists has no independently fixed maximum"
                            .into(),
                    );
                }
                let result = self
                    .call_env(parameters, &arguments, env, states)
                    .map_err(|error| error.reason)
                    .and_then(|inner| self.nested_bound(*body, &inner, states));
                self.call_stack.remove(&symbol);
                result?
            }
            ExprKind::Builtin(Builtin::ListBounded, values) => {
                let length = self
                    .integer_upper(values[1], env, states)
                    .and_then(|length| usize::try_from(length).ok())
                    .ok_or_else(|| "list.bounded maximum is not fixed".to_string())?;
                length.max(self.nested_bound(values[0], env, states)?)
            }
            ExprKind::Builtin(Builtin::ListPermutations, values) => self
                .set_size(values[0], env, states)?
                .max(self.nested_bound(values[0], env, states)?),
            ExprKind::Builtin(
                Builtin::ListMap
                | Builtin::FoldSet
                | Builtin::FoldFunctionOn
                | Builtin::FoldFunction
                | Builtin::SumBy
                | Builtin::FoldList,
                _,
            ) => {
                return Err("its lists come from a function whose results are not bounded".into());
            }
            ExprKind::Builtin(_, values) => {
                let values = values
                    .into_iter()
                    .filter(|value| {
                        !matches!(
                            self.model.expression(*value).kind,
                            ExprKind::Lambda { .. } | ExprKind::Operator(_)
                        )
                    })
                    .collect::<Vec<_>>();
                all(self, &values, env)?
            }
            ExprKind::Apply(function, arguments) => {
                if matches!(
                    self.model.expression(function).kind,
                    ExprKind::Lambda { .. } | ExprKind::Operator(_)
                ) {
                    return Err(
                        "its lists come from a function whose results are not bounded".into(),
                    );
                }
                let _ = arguments;
                self.nested_bound(function, env, states)?
            }
            ExprKind::Unreachable(_) => 0,
            ExprKind::Literal(_)
            | ExprKind::Operator(_)
            | ExprKind::Lambda { .. }
            | ExprKind::Quant { .. } => {
                return Err("this value has no model-fixed maximum list length".into());
            }
        };
        let bound = own.max(inner);
        self.observe(id, bound);
        Ok(bound)
    }

    pub(super) fn binder_env(
        &mut self,
        binders: &[(SymbolId, ExprId)],
        env: &Env,
        states: &BTreeMap<SymbolId, usize>,
    ) -> Result<Env, BoundError> {
        let mut inner = env.clone();
        for (binder, domain) in binders {
            self.visit(*domain, &inner, states)?;
            if matches!(self.model.symbol(*binder).ty, Some(ValueType::List(_))) {
                let bound = self
                    .collection_list_element_bound(*domain, &inner, states)
                    .map_err(|reason| BoundError {
                        span: self.model.expression(*domain).origin.clone(),
                        name: format!("list binder '{}'", self.model.symbol(*binder).source_name),
                        reason,
                    })?;
                inner.lists.insert(*binder, bound);
            }
            self.bind_nested(*binder, *domain, &mut inner, states);
        }
        Ok(inner)
    }

    pub(super) fn call_env(
        &mut self,
        parameters: &[SymbolId],
        arguments: &[ExprId],
        env: &Env,
        states: &BTreeMap<SymbolId, usize>,
    ) -> Result<Env, BoundError> {
        let mut inner = Env::default();
        for (parameter, argument) in parameters.iter().zip(arguments) {
            match self.model.symbol(*parameter).ty.as_ref() {
                Some(ValueType::List(_)) => {
                    let bound =
                        self.list_bound(*argument, env, states)
                            .map_err(|reason| BoundError {
                                span: self.model.expression(*argument).origin.clone(),
                                name: self.list_name(*argument),
                                reason,
                            })?;
                    inner.lists.insert(*parameter, bound);
                }
                Some(ValueType::Int) => {
                    if let (Some(low), Some(high)) = (
                        self.integer_lower(*argument, env, states),
                        self.integer_upper(*argument, env, states),
                    ) {
                        inner.integers.insert(*parameter, (low, high));
                    }
                }
                _ => {}
            }
            if self.has_nested_lists(self.model.symbol(*parameter).ty.as_ref())
                && let Ok(bound) = self.nested_bound(*argument, env, states)
            {
                inner.nested.insert(*parameter, bound);
            }
        }
        Ok(inner)
    }
}
