use super::*;

#[derive(Default)]
pub(super) struct Buffers<'a> {
    leaf: Option<Leaf<'a>>,
    arguments: Vec<Vec<Value<'a>>>,
    instances: Option<Arc<[ActionInstance<'a>]>>,
    lease: Option<eval_cache::CacheLease<'a>>,
}

impl<'a> Buffers<'a> {
    pub(super) fn parked_bytes(&self) -> usize {
        debug_assert!(self.lease.is_none() && self.instances.is_none());
        let leaf_bytes = self.leaf.as_ref().map_or(0, |leaf| {
            debug_assert!(leaf.instances.is_empty());
            memory::vec_bytes(&leaf.arguments)
                .saturating_add(memory::vec_bytes(&leaf.bindings))
                .saturating_add(memory::vec_bytes(&leaf.instances))
        });
        let bytes = leaf_bytes.saturating_add(memory::vec_bytes(&self.arguments));
        self.arguments.iter().fold(bytes, |bytes, values| {
            bytes.saturating_add(memory::vec_bytes(values))
        })
    }

    fn instances(&mut self, explorer: &Explorer<'a>, leaf: &Leaf<'a>) -> Arc<[ActionInstance<'a>]> {
        Arc::clone(
            self.instances
                .get_or_insert_with(|| explorer.intern_instances(&leaf.instances)),
        )
    }

    fn eval_bool(
        &mut self,
        explorer: &Explorer<'a>,
        id: ExprId,
        state: &State<'a>,
        environment: &mut Environment<'a>,
    ) -> Result<bool, RuntimeError> {
        match self.lease.as_mut() {
            Some(cache) => explorer.eval_bool_cached(id, Some(state), environment, cache),
            None => explorer.eval_bool(id, Some(state), environment),
        }
    }

    fn eval(
        &mut self,
        explorer: &Explorer<'a>,
        id: ExprId,
        state: &State<'a>,
        environment: &mut Environment<'a>,
    ) -> Result<Value<'a>, RuntimeError> {
        match self.lease.as_mut() {
            Some(cache) => explorer.eval_cached(id, Some(state), environment, cache),
            None => explorer.eval(id, Some(state), environment),
        }
    }

    fn eval_set(
        &mut self,
        explorer: &Explorer<'a>,
        id: ExprId,
        state: &State<'a>,
        environment: &mut Environment<'a>,
    ) -> Result<ValueSet<'a>, RuntimeError> {
        match self.lease.as_mut() {
            Some(cache) => explorer.eval_set_cached(id, Some(state), environment, cache),
            None => explorer.eval_set_shared(id, Some(state), environment),
        }
    }

    fn recycle(&mut self, mut values: Vec<Value<'a>>) {
        values.clear();
        self.arguments.push(values);
    }
}

const INSTANCE_LIST_LIMIT: usize = 4096;

impl<'a> Explorer<'a> {
    fn intern_instances(&self, instances: &[ActionInstance<'a>]) -> Arc<[ActionInstance<'a>]> {
        self.instance_lists.with(|lists| {
            if let Some(list) = lists.get(instances) {
                return Arc::clone(list);
            }
            if lists.len() >= INSTANCE_LIST_LIMIT {
                lists.clear();
            }
            let list: Arc<[ActionInstance<'a>]> = Arc::from(instances);
            lists.insert(Arc::clone(&list));
            list
        })
    }

    pub(super) fn action_into(
        &self,
        id: ActionId,
        state: &State<'a>,
        environment: &mut Environment<'a>,
        leaf: Option<Leaf<'a>>,
        choose_site: Option<usize>,
        site_counts: Option<&mut SiteCounts>,
        transitions: &mut Vec<Transition<'a>>,
    ) -> Result<(), RuntimeError> {
        crate::count!(action_body_evals);
        if self.no_action_buffers || leaf.is_none() {
            return self.action_into_unbuffered(
                id,
                state,
                environment,
                leaf,
                choose_site,
                site_counts,
                transitions,
            );
        }
        let mut buffers = self
            .action_buffers
            .with(|pool| pool.pop().unwrap_or_default());
        let input = leaf.unwrap();
        let mut leaf = buffers.leaf.take().unwrap_or_else(|| Leaf {
            symbol: input.symbol,
            site_symbol: input.site_symbol,
            arguments: Vec::new(),
            bindings: Vec::new(),
            instances: Vec::new(),
        });
        leaf.symbol = input.symbol;
        leaf.site_symbol = input.site_symbol;
        leaf.arguments.clone_from(&input.arguments);
        leaf.bindings.clone_from(&input.bindings);
        leaf.instances.clone_from(&input.instances);
        buffers.instances = None;
        if !self.no_guard_lease {
            buffers.lease = Some(eval_cache::CacheLease::new());
        }
        let result = self.action_reuse(
            id,
            state,
            environment,
            &mut leaf,
            choose_site,
            site_counts,
            transitions,
            &mut buffers,
        );
        leaf.arguments.clear();
        leaf.bindings.clear();
        for instance in leaf.instances.drain(..) {
            buffers.recycle(instance.arguments);
        }
        buffers.instances = None;
        buffers.lease = None;
        buffers.leaf = Some(leaf);
        self.action_buffers.with(|pool| pool.push(buffers));
        result
    }

    fn guard_enabled(
        &self,
        condition: ExprId,
        state: &State<'a>,
        environment: &mut Environment<'a>,
        buffers: &mut Buffers<'a>,
    ) -> Result<bool, RuntimeError> {
        match self.action_cache.guard(condition, state, environment) {
            actions::action_cache::GuardLookup::Hit(value) => Ok(value),
            lookup => {
                crate::count!(action_guard_evals);
                let value = buffers.eval_bool(self, condition, state, environment)?;
                if let actions::action_cache::GuardLookup::Miss(inputs) = lookup {
                    self.action_cache.remember_guard(inputs, value);
                }
                Ok(value)
            }
        }
    }

    fn action_reuse(
        &self,
        id: ActionId,
        state: &State<'a>,
        environment: &mut Environment<'a>,
        leaf: &mut Leaf<'a>,
        choose_site: Option<usize>,
        mut site_counts: Option<&mut SiteCounts>,
        transitions: &mut Vec<Transition<'a>>,
        buffers: &mut Buffers<'a>,
    ) -> Result<(), RuntimeError> {
        match &self.model.actions[id.0].kind {
            ActionKind::Updates(updates) => {
                let successor = self.updates(updates, Some(state), environment)?;
                if let Some(counts) = site_counts {
                    counts.record(choose_site, leaf.site_symbol.0);
                }
                let instances = buffers.instances(self, leaf);
                transitions.push(self.transition_from(
                    leaf.symbol,
                    leaf.arguments.iter().copied(),
                    &leaf.bindings,
                    instances,
                    successor,
                    Arc::clone(&self.action_spans[id.0]),
                    None,
                ));
                Ok(())
            }
            ActionKind::Guard { condition, body } => {
                if self.guard_enabled(*condition, state, environment, buffers)? {
                    self.action_reuse(
                        *body,
                        state,
                        environment,
                        leaf,
                        choose_site,
                        site_counts,
                        transitions,
                        buffers,
                    )
                } else {
                    Ok(())
                }
            }
            ActionKind::Choice(actions) => {
                for action in actions {
                    self.poll_work()?;
                    self.action_reuse(
                        *action,
                        state,
                        environment,
                        leaf,
                        Some(id.0),
                        site_counts.as_deref_mut(),
                        transitions,
                        buffers,
                    )?;
                }
                Ok(())
            }
            ActionKind::Bound {
                binder,
                domain,
                body,
            } => {
                let values = buffers.eval_set(self, *domain, state, environment)?;
                self.nonempty_choice(*domain, &values)?;
                let saved = environment[binder.0];
                for value in values.iter().copied() {
                    self.poll_work()?;
                    environment[binder.0] = Some(value);
                    leaf.bindings.push((*binder, value));
                    let result = self.action_reuse(
                        *body,
                        state,
                        environment,
                        leaf,
                        Some(id.0),
                        site_counts.as_deref_mut(),
                        transitions,
                        buffers,
                    );
                    leaf.bindings.pop();
                    if result.is_err() {
                        environment[binder.0] = saved;
                        return result;
                    }
                }
                environment[binder.0] = saved;
                Ok(())
            }
            ActionKind::Invoke(symbol, arguments) => {
                let mut values = buffers.arguments.pop().unwrap_or_default();
                for argument in arguments {
                    values.push(buffers.eval(self, *argument, state, environment)?);
                }
                let DefinitionKind::Action { parameters, body } =
                    self.definitions[symbol.0].expect("checked invocation resolves to action")
                else {
                    unreachable!()
                };
                let default_refinement = core::Refinement::default();
                let checked_arguments = if self.no_guard_lease || self.symbol_ranges[symbol.0] {
                    arguments.len()
                } else {
                    0
                };
                for ((argument, parameter), value) in arguments
                    .iter()
                    .zip(parameters)
                    .zip(&values)
                    .take(checked_arguments)
                {
                    let ty = self.model.symbol(*parameter).ty.as_ref().unwrap();
                    let cloned;
                    let refinement = if self.no_guard_lease {
                        cloned = self
                            .model
                            .refinements
                            .get(parameter)
                            .cloned()
                            .unwrap_or_default();
                        &cloned
                    } else {
                        self.model
                            .refinements
                            .get(parameter)
                            .unwrap_or(&default_refinement)
                    };
                    self.check_refinement(
                        ty,
                        refinement,
                        value,
                        Some(state),
                        environment,
                        &self.model.expression(*argument).origin,
                        &self.model.symbol(*parameter).source_name,
                    )?;
                }
                let mark = environment.mark();
                for (parameter, value) in parameters.iter().zip(&values) {
                    environment.bind(parameter.0, Some(*value));
                }
                let mut inner = *body;
                while let ActionKind::Guard { condition, body } = &self.model.actions[inner.0].kind
                {
                    match self.guard_enabled(*condition, state, environment, buffers) {
                        Ok(true) => inner = *body,
                        outcome => {
                            environment.truncate(mark);
                            buffers.recycle(values);
                            return outcome.map(|_| ());
                        }
                    }
                }
                let old_symbol = leaf.symbol;
                let old_site = leaf.site_symbol;
                let kind = &self.model.symbol(*symbol).kind;
                let instance = matches!(kind, SymbolKind::Action | SymbolKind::Branch);
                let outer_instances = if instance {
                    let mut instance_values = buffers.arguments.pop().unwrap_or_default();
                    instance_values.clone_from(&values);
                    leaf.instances.push(ActionInstance {
                        symbol: *symbol,
                        arguments: instance_values,
                    });
                    leaf.site_symbol = *symbol;
                    buffers.instances.take()
                } else {
                    None
                };
                let is_action = matches!(kind, SymbolKind::Action);
                if is_action {
                    leaf.symbol = *symbol;
                    std::mem::swap(&mut leaf.arguments, &mut values);
                }
                let result = self.action_reuse(
                    inner,
                    state,
                    environment,
                    leaf,
                    choose_site,
                    site_counts,
                    transitions,
                    buffers,
                );
                environment.truncate(mark);
                leaf.symbol = old_symbol;
                leaf.site_symbol = old_site;
                if is_action {
                    std::mem::swap(&mut leaf.arguments, &mut values);
                }
                if instance {
                    buffers.recycle(leaf.instances.pop().unwrap().arguments);
                    buffers.instances = outer_instances;
                }
                buffers.recycle(values);
                result
            }
            ActionKind::Assert {
                assertion,
                condition,
                body,
            } => {
                let failed = !buffers.eval_bool(self, *condition, state, environment)?;
                self.action_reuse(
                    *body,
                    state,
                    environment,
                    leaf,
                    choose_site,
                    site_counts,
                    transitions,
                    buffers,
                )?;
                if failed {
                    let instances = buffers.instances(self, leaf);
                    transitions.push(self.transition_from(
                        leaf.symbol,
                        leaf.arguments.iter().copied(),
                        &leaf.bindings,
                        instances,
                        state.clone(),
                        Arc::clone(&self.action_spans[id.0]),
                        Some(*assertion),
                    ));
                }
                Ok(())
            }
        }
    }
}
