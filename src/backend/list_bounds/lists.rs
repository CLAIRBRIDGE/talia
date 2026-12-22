use super::*;

impl<'a> Analyzer<'a> {
    pub(super) fn list_bound(
        &mut self,
        id: ExprId,
        env: &Env,
        states: &BTreeMap<SymbolId, usize>,
    ) -> Result<usize, String> {
        let key = self.analysis_key(id, env, states);
        if let Some(value) = self.list_cache.get(&key) {
            return Ok(*value);
        }
        let result = self.list_bound_uncached(id, env, states);
        if let Ok(value) = &result
            && self.call_stack == key.3
        {
            self.list_cache.insert(key, *value);
        }
        result
    }

    pub(super) fn list_bound_uncached(
        &mut self,
        id: ExprId,
        env: &Env,
        states: &BTreeMap<SymbolId, usize>,
    ) -> Result<usize, String> {
        let expression = self.model.expression(id).clone();
        let bound = match expression.kind {
            ExprKind::Name(symbol) | ExprKind::Prime(symbol) => {
                if let Some(bound) = env.lists.get(&symbol).copied() {
                    bound
                } else if let Some(bound) = env.nested.get(&symbol).copied() {
                    bound
                } else if let Some(bound) = states.get(&symbol).copied() {
                    bound
                } else if let Some(bound) = self.model.scenario_list_max.get(&symbol).copied() {
                    bound
                } else if let Some(DefinitionKind::Value(value)) = self.definitions[symbol.0] {
                    self.list_bound(*value, env, states)?
                } else {
                    return Err(match self.model.symbol(symbol).kind {
                        SymbolKind::Parameter => format!(
                            "parameter '{}' has no fixed list value in the model's scenarios",
                            self.model.symbol(symbol).source_name
                        ),
                        _ => format!(
                            "the model does not fix the longest value of '{}'",
                            self.model.symbol(symbol).source_name
                        ),
                    });
                }
            }
            ExprKind::Builtin(Builtin::ListEmpty | Builtin::ListOf, ref values) => values.len(),
            ExprKind::Builtin(Builtin::ListAppend, ref values) => self
                .list_bound(values[0], env, states)?
                .checked_add(1)
                .ok_or_else(|| "its length overflows the supported host size".to_string())?,
            ExprKind::Builtin(Builtin::ListConcat, ref values) => self
                .list_bound(values[0], env, states)?
                .checked_add(self.list_bound(values[1], env, states)?)
                .ok_or_else(|| {
                    "its concatenated length overflows the supported host size".to_string()
                })?,
            ExprKind::Builtin(Builtin::ListRest, ref values) => {
                self.list_bound(values[0], env, states)?.saturating_sub(1)
            }
            ExprKind::Builtin(
                Builtin::ListFilter
                | Builtin::ListMap
                | Builtin::ListRemoveAt
                | Builtin::ListRemoveAll
                | Builtin::ListRotate,
                ref values,
            ) => self.list_bound(values[0], env, states)?,
            ExprKind::Builtin(Builtin::ListSlice, ref values) => {
                let length = self.list_bound(values[0], env, states)?;
                match (
                    self.integer_lower(values[1], env, states),
                    self.integer_lower(values[2], env, states),
                    self.integer_upper(values[2], env, states),
                ) {
                    (Some(start), Some(stop_low), Some(stop)) if start >= 0 && stop_low >= 0 => {
                        let slice = stop.saturating_sub(start).max(0);
                        length.min(usize::try_from(slice).unwrap_or(usize::MAX))
                    }
                    _ => length,
                }
            }
            ExprKind::Builtin(Builtin::SetToList, ref values) => {
                self.set_size(values[0], env, states)?
            }
            ExprKind::Builtin(Builtin::MapToList, ref values) => {
                let length = self.integer_upper(values[1], env, states).ok_or_else(|| {
                    "functions.to_list length is not fixed by the model".to_string()
                })?;
                usize::try_from(length)
                    .map_err(|_| "functions.to_list length is negative or too large".to_string())?
            }
            ExprKind::Builtin(Builtin::ListLongestCommonPrefix, ref values) => {
                self.set_list_element_bound(values[0], env, states)?
            }
            ExprKind::Builtin(Builtin::FoldList, ref values) => {
                let iterations = self.list_bound(values[0], env, states)?;
                let mut current = self.list_bound(values[2], env, states)?;
                let ExprKind::Lambda { parameters, body } =
                    self.model.expression(values[1]).kind.clone()
                else {
                    return Err("its list fold callback is not a model-fixed lambda".into());
                };
                for _ in 0..iterations {
                    let mut inner = env.clone();
                    if let Some(parameter) = parameters.first() {
                        inner.lists.insert(*parameter, current);
                    }
                    current = self.list_bound(body, &inner, states)?;
                }
                current
            }
            ExprKind::Call(symbol, ref arguments) => {
                let Some(DefinitionKind::Function { parameters, body }) =
                    self.definitions[symbol.0]
                else {
                    return Err("its function body is not fixed by the model".into());
                };
                if !self.call_stack.insert(symbol) {
                    return Err(
                        "a list-returning recursive call has no independently fixed maximum".into(),
                    );
                }
                let inner = self
                    .call_env(parameters, arguments, env, states)
                    .map_err(|error| error.reason)?;
                let result = self.list_bound(*body, &inner, states);
                self.call_stack.remove(&symbol);
                result?
            }
            ExprKind::Case { ref arms, .. } => arms
                .iter()
                .map(|(_, arm)| self.list_bound(*arm, env, states))
                .collect::<Result<Vec<_>, _>>()?
                .into_iter()
                .max()
                .unwrap_or(0),
            ExprKind::Position(source, position) => {
                if let ExprKind::Tuple(values) = &self.model.expression(source).kind {
                    self.list_bound(values[position], env, states)?
                } else {
                    self.nested_bound(source, env, states)?
                }
            }
            ExprKind::Field(source, ref field) => {
                self.record_field_list_bound(source, field, env, states)?
            }
            ExprKind::Index(source, _) => self.nested_bound(source, env, states)?,
            ExprKind::Apply(source, _)
                if !matches!(
                    self.model.expression(source).kind,
                    ExprKind::Lambda { .. } | ExprKind::Operator(_)
                ) =>
            {
                self.nested_bound(source, env, states)?
            }
            ExprKind::Builtin(
                Builtin::ListFirst
                | Builtin::ListIndex
                | Builtin::ListMax
                | Builtin::ListMin
                | Builtin::SetPick
                | Builtin::SetMax
                | Builtin::SetMin,
                ref values,
            ) => self.nested_bound(values[0], env, states)?,
            ExprKind::After(value) => self.list_bound(value, env, states)?,
            ExprKind::Unreachable(_) => 0,
            _ => return Err("this list expression has no model-fixed maximum length".into()),
        };
        self.observe(id, bound);
        Ok(bound)
    }

    pub(super) fn record_field_list_bound(
        &mut self,
        source: ExprId,
        field: &str,
        env: &Env,
        states: &BTreeMap<SymbolId, usize>,
    ) -> Result<usize, String> {
        match &self.model.expression(source).kind {
            ExprKind::Record(fields) | ExprKind::Message { fields, .. } => fields
                .iter()
                .find(|(name, _)| name == field)
                .map(|(_, value)| self.list_bound(*value, env, states))
                .transpose()?
                .ok_or_else(|| format!("record field '{field}' is missing")),
            ExprKind::RecordUpdate { source, fields } => {
                if let Some((_, value)) = fields.iter().find(|(name, _)| name == field) {
                    self.list_bound(*value, env, states)
                } else {
                    self.record_field_list_bound(*source, field, env, states)
                }
            }
            _ => self.nested_bound(source, env, states).map_err(|reason| {
                format!(
                    "record field '{field}' comes from a value whose list lengths are not fixed: {reason}"
                )
            }),
        }
    }

    pub(super) fn observe(&mut self, id: ExprId, bound: usize) {
        self.expressions
            .entry(id)
            .and_modify(|current| *current = (*current).max(bound))
            .or_insert(bound);
    }

    pub(super) fn list_name(&self, id: ExprId) -> String {
        match &self.model.expression(id).kind {
            ExprKind::Name(symbol) | ExprKind::Prime(symbol) => {
                format!("list '{}'", self.model.symbol(*symbol).source_name)
            }
            ExprKind::Builtin(builtin, _) => format!("list expression '{builtin:?}'"),
            ExprKind::Call(symbol, _) => {
                format!(
                    "list returned by '{}'",
                    self.model.symbol(*symbol).source_name
                )
            }
            _ => "list expression".into(),
        }
    }
}
