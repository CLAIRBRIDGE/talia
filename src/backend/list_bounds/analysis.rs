use super::*;

impl<'a> Analyzer<'a> {
    pub(super) fn new(model: &'a Model) -> Self {
        let mut definitions = vec![None; model.symbols.len()];
        for definition in &model.definitions {
            definitions[definition.symbol.0] = Some(&definition.kind);
        }
        Self {
            model,
            definitions,
            expressions: BTreeMap::new(),
            call_stack: BTreeSet::new(),
            visited: Default::default(),
            list_cache: Default::default(),
            nested_cache: Default::default(),
            integer_cache: Default::default(),
            set_cache: Default::default(),
            free_cache: Default::default(),
            init_writes: model
                .actions
                .iter()
                .enumerate()
                .filter_map(|(id, action)| {
                    let ActionKind::Updates(updates) = &action.kind else {
                        return None;
                    };
                    let mut index = InitWrites::default();
                    for (position, write) in updates.writes.iter().enumerate() {
                        match write {
                            Write::Set { state, .. } | Write::Entries { state, .. } => {
                                index.states.entry(*state).or_default().push(position);
                            }
                            Write::Uniform { .. } => index.uniform.push(position),
                            Write::Keep(_) => {}
                        }
                    }
                    Some((ActionId(id), index))
                })
                .collect(),
            #[cfg(test)]
            legacy_init_scan: false,
        }
    }

    pub(super) fn analyze(self, steps: Option<usize>) -> Result<Bounds, BoundError> {
        self.analyze_mode(steps, false)
    }

    pub(super) fn analyze_mode(
        mut self,
        steps: Option<usize>,
        finite: bool,
    ) -> Result<Bounds, BoundError> {
        let list_states = self
            .model
            .states
            .iter()
            .copied()
            .filter(|state| self.holds_lists(*state))
            .collect::<Vec<_>>();
        if steps.is_none()
            && let Some(state) = self.model.states.iter().copied().find(|state| {
                type_contains_list(
                    self.model,
                    self.model.symbol(*state).ty.as_ref().expect("typed state"),
                    &mut BTreeSet::new(),
                )
            })
        {
            let symbol = self.model.symbol(state);
            let name = if matches!(symbol.ty, Some(ValueType::List(_))) {
                format!("state list '{}'", symbol.source_name)
            } else {
                format!("list nested in state '{}'", symbol.source_name)
            };
            return Err(BoundError {
                span: symbol.origin.clone(),
                name,
                reason: "an inductive pre-state is arbitrary and has no model-level maximum length"
                    .into(),
            });
        }

        let mut states = BTreeMap::new();
        let mut unresolved = list_states.iter().copied().collect::<BTreeSet<_>>();
        let mut unresolved_errors = BTreeMap::new();
        let mut assigned_values = BTreeSet::new();
        let mut augments = BTreeMap::<SymbolId, usize>::new();
        for pass in 0..=list_states.len() {
            let before = unresolved.len();
            for definition in &self.model.definitions {
                if let DefinitionKind::Init(body) = definition.kind {
                    let current = states.clone();
                    let mut found = Vec::new();
                    let pending = (pass != 0).then_some(&unresolved);
                    #[cfg(test)]
                    let pending = if self.legacy_init_scan { None } else { pending };
                    self.collect_writes(
                        body,
                        &Env::default(),
                        &current,
                        pending,
                        &mut |this, state, value, augment, env, current| {
                            assigned_values.insert(value);
                            if !unresolved.contains(&state) || !this.holds_lists(state) {
                                return Ok(());
                            }
                            match this.nested_bound(value, env, current) {
                                Ok(bound) if augment => {
                                    this.observe(value, bound);
                                    augments
                                        .entry(state)
                                        .and_modify(|value| *value = (*value).max(bound))
                                        .or_insert(bound);
                                }
                                Ok(bound) => {
                                    this.observe(value, bound);
                                    found.push((state, bound));
                                }
                                Err(reason) => {
                                    unresolved_errors.insert(
                                        state,
                                        (this.model.expression(value).origin.clone(), reason),
                                    );
                                }
                            }
                            Ok(())
                        },
                    )?;
                    for (state, bound) in found {
                        states
                            .entry(state)
                            .and_modify(|value| *value = (*value).max(bound))
                            .or_insert(bound);
                        unresolved.remove(&state);
                        unresolved_errors.remove(&state);
                    }
                }
            }
            if unresolved.is_empty() || unresolved.len() == before {
                break;
            }
        }
        if let Some(state) = unresolved.first().copied() {
            let symbol = self.model.symbol(state);
            let (span, reason) = unresolved_errors.remove(&state).unwrap_or_else(|| {
                (
                    symbol.origin.clone(),
                    "its longest initial length is not fixed by the model".into(),
                )
            });
            return Err(BoundError {
                span,
                name: self.state_list_name(state),
                reason: format!("its initial value has no fixed maximum length: {reason}"),
            });
        }
        for (state, bound) in augments {
            states
                .entry(state)
                .and_modify(|value| *value = (*value).max(bound))
                .or_insert(bound);
        }

        let step_actions = self
            .model
            .definitions
            .iter()
            .filter_map(|definition| match &definition.kind {
                DefinitionKind::Spec { step, .. } => Some(*step),
                _ => None,
            })
            .collect::<BTreeSet<_>>();
        let step_bodies = step_actions
            .into_iter()
            .filter_map(|step| match self.definitions[step.0] {
                Some(DefinitionKind::Action { body, .. }) => Some(*body),
                _ => None,
            })
            .collect::<Vec<_>>();
        let mut stable = list_states.is_empty();
        for _ in 0..steps.unwrap_or(0) {
            let current = states.clone();
            let mut next = current.clone();
            for body in &step_bodies {
                self.collect_writes(
                    *body,
                    &Env::default(),
                    &current,
                    None,
                    &mut |this, state, value, _augment, env, state_bounds| {
                        assigned_values.insert(value);
                        if !this.holds_lists(state) {
                            return Ok(());
                        }
                        let bound =
                            this.nested_bound(value, env, state_bounds)
                                .map_err(|reason| BoundError {
                                    span: this.model.expression(value).origin.clone(),
                                    name: this.state_list_name(state),
                                    reason,
                                })?;
                        this.observe(value, bound);
                        next.entry(state)
                            .and_modify(|value| *value = (*value).max(bound))
                            .or_insert(bound);
                        Ok(())
                    },
                )?;
            }
            stable = next == states;
            states = next;
            if finite && stable {
                break;
            }
        }

        if finite {
            if !stable {
                let symbol = self.model.symbol(list_states[0]);
                return Err(BoundError {
                    span: symbol.origin.clone(),
                    name: symbol.source_name.clone(),
                    reason: "no transition-closed list capacity was proved".into(),
                });
            }
            return Ok(Bounds {
                #[cfg(any(feature = "native", test))]
                capacity: states.values().copied().max().unwrap_or(0),
                #[cfg(any(feature = "native", target_arch = "wasm32"))]
                states,
                expressions: self.expressions,
            });
        }
        let reachable = self.model.reachable_expressions();
        for id in reachable {
            if !assigned_values.contains(&id) && !self.has_free_local(id, &mut Vec::new()) {
                self.visit(id, &Env::default(), &states)?;
            }
        }
        for (state, bound) in &states {
            let ids = self
                .model
                .expressions
                .iter()
                .enumerate()
                .filter_map(|(index, expression)| {
                    matches!(expression.kind, ExprKind::Name(symbol) | ExprKind::Prime(symbol) if symbol == *state)
                        .then_some(ExprId(index))
                })
                .collect::<Vec<_>>();
            for id in ids {
                self.observe(id, *bound);
            }
        }
        Ok(Bounds {
            #[cfg(any(feature = "native", target_arch = "wasm32"))]
            states,
            #[cfg(any(feature = "native", test))]
            capacity: self
                .expressions
                .values()
                .copied()
                .max()
                .unwrap_or(0)
                .max(self.model.scenario_list_capacity),
            expressions: self.expressions,
        })
    }

    pub(super) fn collect_writes(
        &mut self,
        id: ActionId,
        env: &Env,
        states: &BTreeMap<SymbolId, usize>,
        pending: Option<&BTreeSet<SymbolId>>,
        callback: &mut impl FnMut(
            &mut Self,
            SymbolId,
            ExprId,
            bool,
            &Env,
            &BTreeMap<SymbolId, usize>,
        ) -> Result<(), BoundError>,
    ) -> Result<(), BoundError> {
        if let ActionKind::Updates(updates) = &self.model.actions[id.0].kind {
            let positions = if let Some(pending) = pending {
                let index = &self.init_writes[&id];
                let mut positions = index.uniform.clone();
                for state in pending {
                    if let Some(writes) = index.states.get(state) {
                        positions.extend(writes);
                    }
                }
                positions.sort_unstable();
                positions
            } else {
                (0..updates.writes.len()).collect()
            };
            for position in positions {
                let write = updates.writes[position].clone();
                match write {
                    Write::Set { state, value, .. } => {
                        callback(self, state, value, false, env, states)?;
                    }
                    Write::Uniform {
                        state,
                        binder,
                        domain,
                        value,
                    } => {
                        self.visit(domain, env, states)?;
                        let mut inner = env.clone();
                        self.bind_nested(binder, domain, &mut inner, states);
                        callback(self, state, domain, false, env, states)?;
                        callback(self, state, value, false, &inner, states)?;
                    }
                    Write::Entries { state, entries, .. } => {
                        for entry in entries {
                            for key in entry.keys {
                                callback(self, state, key, true, env, states)?;
                            }
                            callback(self, state, entry.value, true, env, states)?;
                        }
                    }
                    Write::Keep(_) => {}
                }
            }
            return Ok(());
        }
        match self.model.actions[id.0].kind.clone() {
            ActionKind::Updates(_) => unreachable!(),
            ActionKind::Guard { condition, body } => {
                self.visit(condition, env, states)?;
                self.collect_writes(body, env, states, pending, callback)?;
            }
            ActionKind::Assert {
                condition, body, ..
            } => {
                self.visit(condition, env, states)?;
                self.collect_writes(body, env, states, pending, callback)?;
            }
            ActionKind::Choice(bodies) => {
                for body in bodies {
                    self.collect_writes(body, env, states, pending, callback)?;
                }
            }
            ActionKind::Bound {
                binder,
                domain,
                body,
            } => {
                self.visit(domain, env, states)?;
                let mut inner = env.clone();
                if matches!(self.model.symbol(binder).ty, Some(ValueType::List(_))) {
                    let bound =
                        self.set_list_element_bound(domain, env, states)
                            .map_err(|reason| BoundError {
                                span: self.model.expression(domain).origin.clone(),
                                name: format!(
                                    "list choice '{}'",
                                    self.model.symbol(binder).source_name
                                ),
                                reason,
                            })?;
                    inner.lists.insert(binder, bound);
                }
                self.bind_nested(binder, domain, &mut inner, states);
                self.collect_writes(body, &inner, states, pending, callback)?;
            }
            ActionKind::Invoke(symbol, arguments) => {
                for argument in &arguments {
                    self.visit(*argument, env, states)?;
                }
                if let Some(DefinitionKind::Action { parameters, body }) =
                    self.definitions[symbol.0]
                {
                    let inner = self.call_env(parameters, &arguments, env, states)?;
                    self.collect_writes(*body, &inner, states, pending, callback)?;
                }
            }
        }
        Ok(())
    }
}
