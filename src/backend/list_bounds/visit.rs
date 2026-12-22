use super::*;

impl<'a> Analyzer<'a> {
    pub(super) fn has_free_local(&self, id: ExprId, bound: &mut Vec<SymbolId>) -> bool {
        let key = (id, bound.clone());
        if let Some(value) = self.free_cache.borrow().get(&key) {
            return *value;
        }
        let result = self.has_free_local_uncached(id, bound);
        self.free_cache.borrow_mut().insert(key, result);
        result
    }

    fn has_free_local_uncached(&self, id: ExprId, bound: &mut Vec<SymbolId>) -> bool {
        match &self.model.expression(id).kind {
            ExprKind::Literal(_) | ExprKind::Operator(_) | ExprKind::Unreachable(_) => false,
            ExprKind::Name(symbol) | ExprKind::Prime(symbol) => {
                self.model.symbol(*symbol).kind == SymbolKind::Local && !bound.contains(symbol)
            }
            ExprKind::Lambda { parameters, body } => {
                let count = bound.len();
                bound.extend(parameters);
                let found = self.has_free_local(*body, bound);
                bound.truncate(count);
                found
            }
            ExprKind::After(value)
            | ExprKind::Unary(_, value)
            | ExprKind::Field(value, _)
            | ExprKind::Position(value, _) => self.has_free_local(*value, bound),
            ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                self.has_free_local(*left, bound) || self.has_free_local(*right, bound)
            }
            ExprKind::Call(_, values) | ExprKind::Builtin(_, values) | ExprKind::Tuple(values) => {
                values
                    .iter()
                    .any(|value| self.has_free_local(*value, bound))
            }
            ExprKind::Apply(function, values) => {
                self.has_free_local(*function, bound)
                    || values
                        .iter()
                        .any(|value| self.has_free_local(*value, bound))
            }
            ExprKind::Record(fields) | ExprKind::Message { fields, .. } => fields
                .iter()
                .any(|(_, value)| self.has_free_local(*value, bound)),
            ExprKind::RecordUpdate { source, fields } => {
                self.has_free_local(*source, bound)
                    || fields
                        .iter()
                        .any(|(_, value)| self.has_free_local(*value, bound))
            }
            ExprKind::MapLiteral(entries) => entries.iter().any(|(key, value)| {
                self.has_free_local(*key, bound) || self.has_free_local(*value, bound)
            }),
            ExprKind::MapUpdate {
                source, entries, ..
            } => {
                self.has_free_local(*source, bound)
                    || entries.iter().any(|(key, value)| {
                        self.has_free_local(*key, bound) || self.has_free_local(*value, bound)
                    })
            }
            ExprKind::Quant {
                binder,
                domain,
                value,
                ..
            } => {
                if self.has_free_local(*domain, bound) {
                    return true;
                }
                bound.push(*binder);
                let found = self.has_free_local(*value, bound);
                bound.pop();
                found
            }
            ExprKind::Map { binders, value }
            | ExprKind::SetFilter {
                binders,
                predicate: value,
            }
            | ExprKind::SetMap {
                binders,
                value,
                predicate: None,
            } => self.has_free_local_binders(binders, *value, None, bound),
            ExprKind::SetMap {
                binders,
                value,
                predicate,
            } => self.has_free_local_binders(binders, *value, *predicate, bound),
            ExprKind::Case { value, arms } => {
                self.has_free_local(*value, bound)
                    || arms.iter().any(|(_, arm)| self.has_free_local(*arm, bound))
            }
        }
    }

    pub(super) fn has_free_local_binders(
        &self,
        binders: &[(SymbolId, ExprId)],
        value: ExprId,
        predicate: Option<ExprId>,
        bound: &mut Vec<SymbolId>,
    ) -> bool {
        let count = bound.len();
        for (binder, domain) in binders {
            if self.has_free_local(*domain, bound) {
                bound.truncate(count);
                return true;
            }
            bound.push(*binder);
        }
        let found = predicate.is_some_and(|predicate| self.has_free_local(predicate, bound))
            || self.has_free_local(value, bound);
        bound.truncate(count);
        found
    }

    pub(super) fn visit(
        &mut self,
        id: ExprId,
        env: &Env,
        states: &BTreeMap<SymbolId, usize>,
    ) -> Result<(), BoundError> {
        let key = self.analysis_key(id, env, states);
        if self.visited.contains(&key) {
            return Ok(());
        }
        let result = self.visit_uncached(id, env, states);
        if result.is_ok() && self.call_stack == key.3 {
            self.visited.insert(key);
        }
        result
    }

    pub(super) fn visit_uncached(
        &mut self,
        id: ExprId,
        env: &Env,
        states: &BTreeMap<SymbolId, usize>,
    ) -> Result<(), BoundError> {
        let expression = self.model.expression(id).clone();
        macro_rules! visit {
            ($value:expr) => {
                self.visit($value, env, states)?
            };
        }
        match expression.kind.clone() {
            ExprKind::Literal(_)
            | ExprKind::Unreachable(_)
            | ExprKind::Name(_)
            | ExprKind::Prime(_)
            | ExprKind::Operator(_) => {}
            ExprKind::After(value)
            | ExprKind::Unary(_, value)
            | ExprKind::Field(value, _)
            | ExprKind::Position(value, _) => visit!(value),
            ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                visit!(left);
                visit!(right);
            }
            ExprKind::Call(symbol, arguments) => {
                for argument in &arguments {
                    visit!(*argument);
                }
                if self.call_stack.insert(symbol) {
                    if let Some(DefinitionKind::Function { parameters, body }) =
                        self.definitions[symbol.0]
                    {
                        let inner = self.call_env(parameters, &arguments, env, states)?;
                        self.visit(*body, &inner, states)?;
                    }
                    self.call_stack.remove(&symbol);
                }
            }
            ExprKind::Apply(function, arguments) => {
                visit!(function);
                for argument in arguments {
                    visit!(argument);
                }
            }
            ExprKind::Builtin(_, values) | ExprKind::Tuple(values) => {
                for value in values {
                    visit!(value);
                }
            }
            ExprKind::Lambda { .. } => {}
            ExprKind::Record(fields) | ExprKind::Message { fields, .. } => {
                for (_, value) in fields {
                    visit!(value);
                }
            }
            ExprKind::RecordUpdate { source, fields } => {
                visit!(source);
                for (_, value) in fields {
                    visit!(value);
                }
            }
            ExprKind::MapLiteral(entries) => {
                for (key, value) in entries {
                    visit!(key);
                    visit!(value);
                }
            }
            ExprKind::MapUpdate {
                source, entries, ..
            } => {
                visit!(source);
                for (key, value) in entries {
                    visit!(key);
                    visit!(value);
                }
            }
            ExprKind::Map { binders, value }
            | ExprKind::SetFilter {
                binders,
                predicate: value,
            } => {
                let inner = self.binder_env(&binders, env, states)?;
                self.visit(value, &inner, states)?;
            }
            ExprKind::SetMap {
                binders,
                value,
                predicate,
            } => {
                let inner = self.binder_env(&binders, env, states)?;
                self.visit(value, &inner, states)?;
                if let Some(predicate) = predicate {
                    self.visit(predicate, &inner, states)?;
                }
            }
            ExprKind::Quant {
                binder,
                domain,
                value,
                ..
            } => {
                visit!(domain);
                let mut inner = env.clone();
                if matches!(self.model.symbol(binder).ty, Some(ValueType::List(_))) {
                    let bound = self
                        .collection_list_element_bound(domain, env, states)
                        .map_err(|reason| BoundError {
                            span: self.model.expression(domain).origin.clone(),
                            name: format!(
                                "list binder '{}'",
                                self.model.symbol(binder).source_name
                            ),
                            reason,
                        })?;
                    inner.lists.insert(binder, bound);
                }
                self.bind_nested(binder, domain, &mut inner, states);
                self.visit(value, &inner, states)?;
            }
            ExprKind::Case { value, arms } => {
                visit!(value);
                for (_, arm) in arms {
                    visit!(arm);
                }
            }
        }
        if matches!(expression.ty, ValueType::List(_)) {
            let bound = self
                .list_bound(id, env, states)
                .map_err(|reason| BoundError {
                    span: expression.origin.clone(),
                    name: self.list_name(id),
                    reason,
                })?;
            self.observe(id, bound);
        }
        if let ExprKind::Builtin(Builtin::ListBounded, values) = &expression.kind {
            let bound = self
                .integer_upper(values[1], env, states)
                .ok_or_else(|| BoundError {
                    span: expression.origin.clone(),
                    name: "lists produced by 'list.bounded'".into(),
                    reason: "its maximum length is not a fixed nonnegative integer".into(),
                })?;
            let bound = usize::try_from(bound).map_err(|_| BoundError {
                span: expression.origin.clone(),
                name: "lists produced by 'list.bounded'".into(),
                reason: "its maximum length is negative or too large".into(),
            })?;
            self.observe(id, bound);
        }
        Ok(())
    }
}
