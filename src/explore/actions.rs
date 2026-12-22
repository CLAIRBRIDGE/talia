use super::*;

#[path = "action_cache.rs"]
pub(super) mod action_cache;

impl<'a> Explorer<'a> {
    pub(super) fn action(
        &self,
        id: ActionId,
        state: &State<'a>,
        environment: &mut Environment<'a>,
        leaf: Option<Leaf<'a>>,
        choose_site: Option<usize>,
        site_counts: Option<&mut SiteCounts>,
    ) -> Result<Vec<Transition<'a>>, RuntimeError> {
        let mut transitions = Vec::new();
        self.action_into(
            id,
            state,
            environment,
            leaf,
            choose_site,
            site_counts,
            &mut transitions,
        )?;
        Ok(transitions)
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn transition(
        &self,
        leaf: Leaf<'a>,
        successor: State<'a>,
        edge: Arc<Span>,
        assertion: Option<usize>,
    ) -> Transition<'a> {
        let instances = Arc::from(leaf.instances);
        self.transition_from(
            leaf.symbol,
            leaf.arguments,
            &leaf.bindings,
            instances,
            successor,
            edge,
            assertion,
        )
    }

    pub(super) fn transition_from(
        &self,
        action: SymbolId,
        values: impl IntoIterator<Item = Value<'a>>,
        bindings: &[(SymbolId, Value<'a>)],
        instances: Arc<[ActionInstance<'a>]>,
        successor: State<'a>,
        edge: Arc<Span>,
        assertion: Option<usize>,
    ) -> Transition<'a> {
        let symbol = self.model.symbol(action);
        let parameter_ids = symbol
            .signature
            .as_ref()
            .map(|signature| signature.parameters.as_slice())
            .unwrap_or(&[]);
        let mut arguments = Vec::with_capacity(parameter_ids.len() + bindings.len());
        arguments.extend(
            parameter_ids
                .iter()
                .zip(values)
                .map(|(parameter, value)| (*parameter, value)),
        );
        for binding in bindings {
            if !arguments.iter().any(|(name, value)| {
                self.symbol_names[name.0] == self.symbol_names[binding.0.0] && *value == binding.1
            }) {
                arguments.push(*binding);
            }
        }
        Transition {
            action,
            arguments,
            source: Arc::clone(&self.symbol_spans[action.0]),
            edge,
            successor,
            instances,
            assertion,
        }
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn nonempty_choice(
        &self,
        domain: ExprId,
        values: &ValueSet<'a>,
    ) -> Result<(), RuntimeError> {
        if values.is_empty() && self.model.constant_domain(domain) {
            return Err(RuntimeError {
                stop: None,
                message: "choose has no candidates (empty choice)".into(),
                source: self.model.expression(domain).origin.clone(),
            });
        }
        Ok(())
    }
}

impl<'a> Explorer<'a> {
    pub(super) fn initial_action(
        &self,
        id: ActionId,
        environment: &mut Environment<'a>,
    ) -> Result<Vec<State<'a>>, RuntimeError> {
        self.poll_work()?;
        let action = &self.model.actions[id.0];
        match &action.kind {
            ActionKind::Updates(updates) => Ok(vec![self.updates(updates, None, environment)?]),
            ActionKind::Bound {
                binder,
                domain,
                body,
            } => {
                let values = self.eval_set_shared(*domain, None, environment)?;
                self.nonempty_choice(*domain, &values)?;
                let saved = environment[binder.0];
                let mut states = Vec::new();
                for value in values.iter().cloned() {
                    if self.stop.is_none() && crate::trace::stop_reaches_evaluation() {
                        if crate::test_hook!(os "MEMORY_DURING_RECONSTRUCTION").is_some() {
                            crate::observe::engine_event(
                                "reconstruction_evaluation_stopped",
                                || serde_json::json!({}),
                            );
                        }
                        return Err(RuntimeError {
                            stop: Some(StopCause::interrupt()),
                            message: "stopped".into(),
                            source: self.model.expression(*domain).origin.clone(),
                        });
                    }
                    environment[binder.0] = Some(value);
                    states.extend(self.initial_action(*body, environment)?);
                }
                environment[binder.0] = saved;
                Ok(states)
            }
            ActionKind::Choice(actions) => {
                let mut states = Vec::new();
                for action in actions {
                    states.extend(self.initial_action(*action, environment)?);
                }
                Ok(states)
            }
            ActionKind::Guard { condition, body } => {
                if self.eval_bool(*condition, None, environment)? {
                    self.initial_action(*body, environment)
                } else {
                    Ok(Vec::new())
                }
            }
            ActionKind::Invoke(..) => unreachable!("checked init cannot invoke actions"),
            ActionKind::Assert { .. } => unreachable!("checked init cannot contain assertions"),
        }
    }
}
