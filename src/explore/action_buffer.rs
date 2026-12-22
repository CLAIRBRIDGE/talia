use super::*;

impl<'a> Explorer<'a> {
    pub(super) fn action_into_unbuffered(
        &self,
        id: ActionId,
        state: &State<'a>,
        environment: &mut Environment<'a>,
        leaf: Option<Leaf<'a>>,
        choose_site: Option<usize>,
        mut site_counts: Option<&mut SiteCounts>,
        transitions: &mut Vec<Transition<'a>>,
    ) -> Result<(), RuntimeError> {
        let action = &self.model.actions[id.0];
        match &action.kind {
            ActionKind::Updates(updates) => {
                let successor = self.updates(updates, Some(state), environment)?;
                let leaf = leaf.expect("step action supplies a leaf");
                if let Some(site_counts) = site_counts {
                    site_counts.record(choose_site, leaf.site_symbol.0);
                }
                transitions.push(self.transition(
                    leaf,
                    successor,
                    Arc::clone(&self.action_spans[id.0]),
                    None,
                ));
                Ok(())
            }
            ActionKind::Guard { condition, body } => {
                let enabled = match self.action_cache.guard(*condition, state, environment) {
                    actions::action_cache::GuardLookup::Hit(value) => value,
                    lookup => {
                        let value = self.eval_bool(*condition, Some(state), environment)?;
                        if let actions::action_cache::GuardLookup::Miss(inputs) = lookup {
                            self.action_cache.remember_guard(inputs, value);
                        }
                        value
                    }
                };
                if enabled {
                    self.action_into_unbuffered(
                        *body,
                        state,
                        environment,
                        leaf,
                        choose_site,
                        site_counts,
                        transitions,
                    )
                } else {
                    Ok(())
                }
            }
            ActionKind::Choice(actions) => {
                for action in actions {
                    self.poll_work()?;
                    self.action_into_unbuffered(
                        *action,
                        state,
                        environment,
                        leaf.clone(),
                        Some(id.0),
                        site_counts.as_deref_mut(),
                        transitions,
                    )?;
                }
                Ok(())
            }
            ActionKind::Bound {
                binder,
                domain,
                body,
            } => {
                let values = self.eval_set_shared(*domain, Some(state), environment)?;
                self.nonempty_choice(*domain, &values)?;
                let saved = environment[binder.0];
                for value in values.iter().cloned() {
                    self.poll_work()?;
                    environment[binder.0] = Some(value);
                    let mut next_leaf = leaf.clone().expect("step action supplies a leaf");
                    next_leaf.bindings.push((*binder, value));
                    let result = self.action_into_unbuffered(
                        *body,
                        state,
                        environment,
                        Some(next_leaf),
                        Some(id.0),
                        site_counts.as_deref_mut(),
                        transitions,
                    );
                    if result.is_err() {
                        environment[binder.0] = saved;
                        return result;
                    }
                }
                environment[binder.0] = saved;
                Ok(())
            }
            ActionKind::Invoke(symbol, arguments) => {
                let values = arguments
                    .iter()
                    .map(|argument| self.eval(*argument, Some(state), environment))
                    .collect::<Result<Vec<_>, _>>()?;
                let DefinitionKind::Action { parameters, body } =
                    self.definitions[symbol.0].expect("checked invocation resolves to action")
                else {
                    unreachable!()
                };
                for ((argument, parameter), value) in arguments.iter().zip(parameters).zip(&values)
                {
                    let ty = self.model.symbol(*parameter).ty.as_ref().unwrap();
                    let refinement = self
                        .model
                        .refinements
                        .get(parameter)
                        .cloned()
                        .unwrap_or_default();
                    self.check_refinement(
                        ty,
                        &refinement,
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
                let mut next_leaf = leaf.expect("step action supplies a leaf");
                if matches!(
                    self.model.symbol(*symbol).kind,
                    SymbolKind::Action | SymbolKind::Branch
                ) {
                    next_leaf.instances.push(ActionInstance {
                        symbol: *symbol,
                        arguments: values.clone(),
                    });
                    next_leaf.site_symbol = *symbol;
                }
                if matches!(self.model.symbol(*symbol).kind, SymbolKind::Action) {
                    next_leaf.symbol = *symbol;
                    next_leaf.arguments = values;
                }
                let result = self.action_into_unbuffered(
                    *body,
                    state,
                    environment,
                    Some(next_leaf),
                    choose_site,
                    site_counts,
                    transitions,
                );
                environment.truncate(mark);
                result
            }
            ActionKind::Assert {
                assertion,
                condition,
                body,
            } => {
                let failed = !self.eval_bool(*condition, Some(state), environment)?;
                self.action_into_unbuffered(
                    *body,
                    state,
                    environment,
                    leaf.clone(),
                    choose_site,
                    site_counts,
                    transitions,
                )?;
                if failed {
                    let leaf = leaf.expect("step action supplies a leaf");
                    transitions.push(self.transition(
                        leaf,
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
