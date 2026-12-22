use super::*;

#[derive(Clone, Debug)]
pub struct BlockedAction {
    pub action: String,
    pub guards: Vec<Span>,
}

#[derive(Clone, Debug)]
pub struct StepActionStatus {
    pub step_takes: BTreeMap<String, bool>,
    pub blocked: Vec<BlockedAction>,
}

type GuardMap = BTreeMap<SymbolId, BTreeMap<(String, usize, usize), Span>>;

impl<'a> Explorer<'a> {
    pub fn step_action_status(
        &self,
        scenario: &str,
        state: &State<'a>,
    ) -> Result<StepActionStatus, RuntimeError> {
        let mut environment = self.scenario_environment(scenario)?;
        let Some(step) = self.step else {
            return Ok(StepActionStatus {
                step_takes: BTreeMap::new(),
                blocked: Vec::new(),
            });
        };
        let DefinitionKind::Action { body, .. } = self.definitions[step.0].unwrap() else {
            unreachable!()
        };
        let mut stack = Vec::new();
        let mut taken_ids = BTreeSet::new();
        let mut failed: GuardMap = BTreeMap::new();
        self.collect_step_action_status(
            *body,
            state,
            &mut environment,
            &mut stack,
            &mut taken_ids,
            &mut failed,
        )?;
        let mut step_takes = BTreeMap::new();
        for (index, symbol) in self.model.symbols.iter().enumerate() {
            if symbol.kind == SymbolKind::Action
                && Some(SymbolId(index)) != self.step
                && symbol.source_name != "step"
                && self.definitions[index].is_some()
            {
                let taken = taken_ids.contains(&SymbolId(index));
                step_takes
                    .entry(self.symbol_names[index].to_string())
                    .and_modify(|v| *v = *v || taken)
                    .or_insert(taken);
            }
        }
        let mut blocked = Vec::new();
        for (symbol, guards) in failed {
            if taken_ids.contains(&symbol) {
                continue;
            }
            blocked.push(BlockedAction {
                action: self.symbol_names[symbol.0].to_string(),
                guards: guards.into_values().collect(),
            });
        }
        Ok(StepActionStatus {
            step_takes,
            blocked,
        })
    }

    #[cfg(test)]
    pub(crate) fn eval_named_bool(
        &self,
        scenario: &str,
        name: &str,
        state: &State<'a>,
    ) -> Result<bool, RuntimeError> {
        let mut env = self.scenario_environment(scenario)?;
        let (index, _) = self
            .model
            .symbols
            .iter()
            .enumerate()
            .find(|(_, s)| s.source_name == name)
            .expect("named property symbol");
        let Some(DefinitionKind::Value(expr)) = self.definitions[index] else {
            panic!("{name} is not a value definition");
        };
        self.eval_bool(*expr, Some(state), &mut env)
    }

    fn collect_step_action_status(
        &self,
        id: ActionId,
        state: &State<'a>,
        environment: &mut Environment<'a>,
        stack: &mut Vec<SymbolId>,
        taken: &mut BTreeSet<SymbolId>,
        failed: &mut GuardMap,
    ) -> Result<(), RuntimeError> {
        match &self.model.actions[id.0].kind {
            ActionKind::Updates(_) => {
                for sym in stack.iter().copied() {
                    taken.insert(sym);
                }
                Ok(())
            }
            ActionKind::Assert { body, .. } => {
                self.collect_step_action_status(*body, state, environment, stack, taken, failed)
            }
            ActionKind::Guard { condition, body } => {
                if self.eval_bool(*condition, Some(state), environment)? {
                    self.collect_step_action_status(*body, state, environment, stack, taken, failed)
                } else {
                    let span = &self.model.expression(*condition).origin;
                    for &sym in stack.iter() {
                        if !taken.contains(&sym) {
                            let key = (span.file.clone(), span.line, span.column);
                            failed
                                .entry(sym)
                                .or_default()
                                .entry(key)
                                .or_insert_with(|| span.clone());
                        }
                    }
                    Ok(())
                }
            }
            ActionKind::Choice(actions) => {
                for action in actions {
                    self.collect_step_action_status(
                        *action,
                        state,
                        environment,
                        stack,
                        taken,
                        failed,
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
                let saved = environment[binder.0];
                for value in values.iter().copied() {
                    environment[binder.0] = Some(value);
                    let result = self.collect_step_action_status(
                        *body,
                        state,
                        environment,
                        stack,
                        taken,
                        failed,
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
                let mut values = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    values.push(self.eval(*argument, Some(state), environment)?);
                }
                let DefinitionKind::Action { parameters, body } =
                    self.definitions[symbol.0].expect("checked invocation resolves to action")
                else {
                    unreachable!()
                };
                let mut saved = Vec::with_capacity(parameters.len());
                for (parameter, value) in parameters.iter().zip(values) {
                    saved.push((*parameter, environment[parameter.0]));
                    environment[parameter.0] = Some(value);
                }
                let pushed = self.model.symbol(*symbol).kind == SymbolKind::Action;
                if pushed {
                    stack.push(*symbol);
                }
                let result = self.collect_step_action_status(
                    *body,
                    state,
                    environment,
                    stack,
                    taken,
                    failed,
                );
                if pushed {
                    stack.pop();
                }
                for (parameter, previous) in saved {
                    environment[parameter.0] = previous;
                }
                result
            }
        }
    }
}
