use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn initial_paths(
        &mut self,
        id: ActionId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<Vec<(String, Vec<Term>)>, String> {
        let action = &self.model.actions[id.0];
        match &action.kind {
            ActionKind::Updates(updates) => Ok(vec![(
                active.into(),
                self.writes(updates, depth, environment, active)?,
            )]),
            ActionKind::Guard { condition, body } => {
                let condition = self.expr(*condition, depth, environment, active)?;
                self.initial_paths(
                    *body,
                    depth,
                    environment,
                    &and(&[active.into(), condition.text]),
                )
            }
            ActionKind::Choice(actions) => {
                let mut paths = Vec::new();
                for action in actions {
                    paths.extend(self.initial_paths(*action, depth, environment, active)?);
                }
                Ok(paths)
            }
            ActionKind::Bound {
                binder,
                domain,
                body,
            } => {
                let (items, nonempty) = self.choice_domain(*domain, depth, environment, active)?;
                if self.model.constant_domain(*domain) {
                    self.errors.push(ErrorSite {
                        condition: and(&[active.into(), format!("(not {nonempty})")]),
                        span: self.model.expression(*domain).origin.clone(),
                        message: "choose has no candidates (empty choice)".into(),
                    });
                }
                let saved = environment[binder.0].clone();
                let mut paths = Vec::new();
                for item in items {
                    environment[binder.0] = Some(item.value);
                    paths.extend(self.initial_paths(
                        *body,
                        depth,
                        environment,
                        &and(&[active.into(), item.condition]),
                    )?);
                }
                environment[binder.0] = saved;
                Ok(paths)
            }
            ActionKind::Invoke(..) => Err(located(
                &action.origin,
                "not supported on --engine symbolic yet: action invocation in init",
            )),
            ActionKind::Assert { .. } => Err(located(
                &action.origin,
                "an assertion cannot appear in init",
            )),
        }
    }

    pub(super) fn action_paths(
        &mut self,
        id: ActionId,
        depth: usize,
        environment: &mut Environment,
        active: &str,
        leaf: Leaf,
    ) -> Result<Vec<ActionPath>, String> {
        let action = &self.model.actions[id.0];
        match &action.kind {
            ActionKind::Updates(updates) => Ok(vec![ActionPath {
                condition: active.into(),
                writes: self.writes(updates, depth, environment, active)?,
                leaf,
                assertion: None,
            }]),
            ActionKind::Guard { condition, body } => {
                let condition = self.expr(*condition, depth, environment, active)?;
                self.action_paths(
                    *body,
                    depth,
                    environment,
                    &and(&[active.into(), condition.text]),
                    leaf,
                )
            }
            ActionKind::Choice(actions) => {
                let mut paths = Vec::new();
                for action in actions {
                    paths.extend(self.action_paths(
                        *action,
                        depth,
                        environment,
                        active,
                        leaf.clone(),
                    )?);
                }
                Ok(paths)
            }
            ActionKind::Bound {
                binder,
                domain,
                body,
            } => {
                let (items, nonempty) = self.choice_domain(*domain, depth, environment, active)?;
                if self.model.constant_domain(*domain) {
                    self.errors.push(ErrorSite {
                        condition: and(&[active.into(), format!("(not {nonempty})")]),
                        span: self.model.expression(*domain).origin.clone(),
                        message: "choose has no candidates (empty choice)".into(),
                    });
                }
                let saved = environment[binder.0].clone();
                let mut paths = Vec::new();
                for item in items {
                    environment[binder.0] = Some(item.value);
                    paths.extend(self.action_paths(
                        *body,
                        depth,
                        environment,
                        &and(&[active.into(), item.condition]),
                        leaf.clone(),
                    )?);
                }
                environment[binder.0] = saved;
                Ok(paths)
            }
            ActionKind::Invoke(symbol, arguments) => {
                let values = arguments
                    .iter()
                    .map(|argument| self.expr(*argument, depth, environment, active))
                    .collect::<Result<Vec<_>, _>>()?;
                let DefinitionKind::Action { parameters, body } = self.definitions[symbol.0]
                    .ok_or_else(|| located(&action.origin, "invoked action has no definition"))?
                else {
                    unreachable!()
                };
                let saved = parameters
                    .iter()
                    .map(|parameter| environment[parameter.0].clone())
                    .collect::<Vec<_>>();
                for (parameter, value) in parameters.iter().zip(&values) {
                    environment[parameter.0] = Some(value.clone());
                }
                let next_leaf = if self.model.symbol(*symbol).kind == SymbolKind::Action {
                    Leaf {
                        symbol: *symbol,
                        arguments: values,
                    }
                } else {
                    leaf
                };
                let result = self
                    .function_argument_ranges(parameters, arguments, depth, environment, active)
                    .and_then(|()| self.action_paths(*body, depth, environment, active, next_leaf));
                for (parameter, value) in parameters.iter().zip(saved) {
                    environment[parameter.0] = value;
                }
                result
            }
            ActionKind::Assert {
                assertion,
                condition,
                body,
            } => {
                let condition = self.expr(*condition, depth, environment, active)?;
                let mut paths =
                    self.action_paths(*body, depth, environment, active, leaf.clone())?;
                let writes = self
                    .model
                    .states
                    .iter()
                    .map(|state| Term {
                        text: state_name(*state, depth),
                        ty: self.model.symbol(*state).ty.clone().unwrap(),
                    })
                    .collect();
                paths.push(ActionPath {
                    condition: and(&[active.into(), format!("(not {})", condition.text)]),
                    writes,
                    leaf,
                    assertion: Some(*assertion),
                });
                Ok(paths)
            }
        }
    }

    pub(super) fn path_clause(
        &self,
        condition: &str,
        writes: &[Term],
        target_depth: usize,
        check_raw_proposals: bool,
    ) -> Result<String, String> {
        let mut terms = vec![condition.into()];
        for (state, value) in self.model.states.iter().zip(writes) {
            let target = state_name(*state, target_depth);
            if check_raw_proposals && self.constructed_fixed_state(*state) {
                let ValueType::Map(key, element) = &value.ty else {
                    unreachable!("fixed-domain state has map type");
                };
                terms.push(format!(
                    "(= {target}_values ({} {}))",
                    map_values_selector(key, element),
                    value.text
                ));
            } else {
                terms.push(format!("(= {target} {})", value.text));
            }
        }
        Ok(and(&terms))
    }

    pub(super) fn stutter_clause(&self, depth: usize) -> String {
        let mut terms = vec![format!("(= {} 0)", action_name(depth))];
        for state in &self.model.states {
            terms.push(format!(
                "(= {} {})",
                state_name(*state, depth + 1),
                state_name(*state, depth)
            ));
        }
        and(&terms)
    }
}
