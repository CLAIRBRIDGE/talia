use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn fair_instances(&mut self) -> Result<Vec<FairInstance>, String> {
        let (_, _, fairness) = self.spec_parts();
        let error_start = self.errors.len();
        let observation_start = self.observations.len();
        let mut instances = Vec::new();
        for clause in &fairness {
            let mut environment = self.base_environment();
            self.expand_fairness(clause, 0, &mut environment, &mut vec![], &mut instances)?;
        }
        self.errors.truncate(error_start);
        self.observations.truncate(observation_start);
        Ok(instances)
    }

    pub(super) fn expand_fairness(
        &mut self,
        clause: &core::Fairness,
        bound: usize,
        environment: &mut Environment,
        conditions: &mut Vec<String>,
        output: &mut Vec<FairInstance>,
    ) -> Result<(), String> {
        if let Some((binder, domain)) = clause.bounds.get(bound) {
            let items = self.whole_run_domain(*domain, 0, environment)?;
            let saved = environment[binder.0].clone();
            for item in items {
                environment[binder.0] = Some(item.value);
                let guarded = item.condition != "true";
                if guarded {
                    conditions.push(item.condition);
                }
                self.expand_fairness(clause, bound + 1, environment, conditions, output)?;
                if guarded {
                    conditions.pop();
                }
            }
            environment[binder.0] = saved;
            return Ok(());
        }
        let arguments = clause
            .arguments
            .iter()
            .map(|argument| self.expr(*argument, 0, environment, "true"))
            .collect::<Result<Vec<_>, _>>()?;
        output.push(FairInstance {
            strong: clause.strong,
            target: clause.target,
            arguments,
            frame: if clause.variables.is_empty() {
                self.model.states.clone()
            } else {
                clause.variables.clone()
            },
            condition: and(conditions),
        });
        Ok(())
    }

    pub(super) fn fair_paths(
        &mut self,
        instance: &FairInstance,
        depth: usize,
    ) -> Result<Vec<ActionPath>, String> {
        let Some(DefinitionKind::Action { parameters, body }) = self.definitions[instance.target.0]
        else {
            return Err(located(
                &self.model.symbol(instance.target).origin,
                "fair target has no action definition",
            ));
        };
        let (parameters, body) = (parameters.clone(), *body);
        let mut environment = self.base_environment();
        for (parameter, value) in parameters.iter().zip(&instance.arguments) {
            environment[parameter.0] = Some(value.clone());
        }
        self.action_paths(
            body,
            depth,
            &mut environment,
            "true",
            Leaf {
                symbol: instance.target,
                arguments: instance.arguments.clone(),
            },
        )
    }

    fn step_includes(
        &mut self,
        action: ActionId,
        instance: &FairInstance,
        depth: usize,
        environment: &mut Environment,
        fuel: usize,
    ) -> Result<bool, String> {
        if fuel == 0 {
            return Ok(false);
        }
        match &self.model.actions[action.0].kind {
            ActionKind::Choice(actions) => {
                for alternative in actions.clone() {
                    if self.step_includes(alternative, instance, depth, environment, fuel - 1)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            ActionKind::Bound {
                binder,
                domain,
                body,
            } => {
                let (binder, domain, body) = (*binder, *domain, *body);
                if !self.model.constant_domain(domain) {
                    return Ok(false);
                }
                let items = self.whole_run_domain(domain, depth, environment)?;
                let saved = environment[binder.0].clone();
                let mut found = false;
                for item in items {
                    if item.condition != "true" {
                        continue;
                    }
                    environment[binder.0] = Some(item.value);
                    if self.step_includes(body, instance, depth, environment, fuel - 1)? {
                        found = true;
                        break;
                    }
                }
                environment[binder.0] = saved;
                Ok(found)
            }
            ActionKind::Invoke(symbol, arguments) => {
                let (symbol, arguments) = (*symbol, arguments.clone());
                let values = arguments
                    .iter()
                    .map(|argument| self.expr(*argument, depth, environment, "true"))
                    .collect::<Result<Vec<_>, _>>()?;
                if symbol == instance.target {
                    return Ok(values.len() == instance.arguments.len()
                        && values
                            .iter()
                            .zip(&instance.arguments)
                            .all(|(left, right)| left.text == right.text));
                }
                let Some(DefinitionKind::Action { parameters, body }) = self.definitions[symbol.0]
                else {
                    return Ok(false);
                };
                let (parameters, body) = (parameters.clone(), *body);
                let saved = parameters
                    .iter()
                    .map(|parameter| environment[parameter.0].clone())
                    .collect::<Vec<_>>();
                for (parameter, value) in parameters.iter().zip(values) {
                    environment[parameter.0] = Some(value);
                }
                let found = self.step_includes(body, instance, depth, environment, fuel - 1);
                for (parameter, value) in parameters.iter().zip(saved) {
                    environment[parameter.0] = value;
                }
                found
            }
            _ => Ok(false),
        }
    }

    fn step_body(&self) -> Option<ActionId> {
        let step = self
            .model
            .symbols
            .iter()
            .position(|symbol| symbol.source_name == "step")?;
        match self.definitions[step] {
            Some(DefinitionKind::Action { body, .. }) => Some(*body),
            _ => None,
        }
    }

    fn step_paths(&mut self, depth: usize) -> Result<Vec<ActionPath>, String> {
        let step = self
            .model
            .symbols
            .iter()
            .position(|symbol| symbol.source_name == "step")
            .map(SymbolId)
            .expect("checked model has step");
        let Some(DefinitionKind::Action { body, .. }) = self.definitions[step.0] else {
            return Err("step has no action definition".into());
        };
        let body = *body;
        let mut environment = self.base_environment();
        let paths = self.action_paths(
            body,
            depth,
            &mut environment,
            "true",
            Leaf {
                symbol: step,
                arguments: vec![],
            },
        )?;
        Ok(paths
            .into_iter()
            .filter(|path| path.assertion.is_none())
            .collect())
    }

    fn step_takes(&self, path: &ActionPath, steps: &[ActionPath]) -> Result<String, String> {
        let same_text = |step: &ActionPath| {
            step.condition == path.condition
                && step
                    .writes
                    .iter()
                    .zip(&path.writes)
                    .all(|(left, right)| left.text == right.text)
        };
        if steps.iter().any(same_text) {
            return Ok("true".into());
        }
        let mut options = Vec::with_capacity(steps.len());
        for step in steps {
            let mut parts = vec![step.condition.clone()];
            for (index, state) in self.model.states.iter().enumerate() {
                let (left, right) = (&step.writes[index].text, &path.writes[index].text);
                if left != right {
                    parts.push(self.state_equal(*state, left, right)?);
                }
            }
            options.push(and(&parts));
        }
        Ok(or(&options))
    }

    pub(super) fn define_fairness(
        &mut self,
        solver: &mut dyn Solver,
        instances: &[FairInstance],
        depth: usize,
    ) -> Result<(), String> {
        let error_start = self.errors.len();
        let observation_start = self.observations.len();
        let live = self.has_spec_constraints();
        let current = self.state_terms(depth);
        let next = self.state_terms(depth + 1);
        let mut environment = self.base_environment();
        let mut closed_steps: Option<Vec<ActionPath>> = None;
        for (index, instance) in instances.iter().enumerate() {
            let mut shared_paths = Vec::new();
            let mut shared_choices = Vec::new();
            let pending_start = self.pending.len();
            let options = self.with_symbolic_binder(&mut environment, &[], |encoder, _| {
                let paths = encoder.fair_paths(instance, depth)?;
                shared_choices = encoder.pending.tail(pending_start).to_vec();
                shared_paths = paths.clone();
                let included = match encoder.step_body() {
                    Some(body) => {
                        let mut scope = encoder.base_environment();
                        encoder.step_includes(body, instance, depth, &mut scope, 64)?
                    }
                    None => false,
                };
                let steps = if included {
                    Vec::new()
                } else if let Some(steps) = &closed_steps {
                    steps.clone()
                } else {
                    let before = encoder.pending.len();
                    let steps = encoder.step_paths(depth)?;
                    if encoder.pending.len() == before {
                        closed_steps = Some(steps.clone());
                    }
                    steps
                };
                let mut options = Vec::new();
                for path in &paths {
                    let mut parts = vec![
                        path.condition.clone(),
                        encoder.frame_changed(&instance.frame, &current, &path.writes)?,
                    ];
                    if !included && path.assertion.is_none() {
                        parts.push(encoder.step_takes(path, &steps)?);
                    }
                    if live {
                        let _ = encoder.successor_live(&path.writes, depth)?;
                    }
                    options.push(and(&parts));
                }
                Ok::<_, String>(options)
            })?;
            let enabled = self.bind_fresh(pending_start, or(&options));
            let name = enabled_name(index, depth);
            solver.declare_const(&name, "Bool")?;
            self.declare_pending(solver)?;
            solver.assert(&format!("(=> {enabled} {name})"))?;

            let pending_start = self.pending.len();
            let relations = self.with_symbolic_binder(&mut environment, &[], |encoder, _| {
                encoder.pending.extend(shared_choices);
                shared_paths
                    .iter()
                    .map(|path| {
                        encoder.path_clause(&path.condition, &path.writes, depth + 1, false)
                    })
                    .collect::<Result<Vec<_>, _>>()
            })?;
            let taken = and(&[
                self.frame_changed(&instance.frame, &current, &next)?,
                self.bind_fresh(pending_start, or(&relations)),
            ]);
            let name = taken_name(index, depth);
            solver.declare_const(&name, "Bool")?;
            self.declare_pending(solver)?;
            solver.assert(&format!("(=> {name} {taken})"))?;
        }
        self.errors.truncate(error_start);
        self.observations.truncate(observation_start);
        Ok(())
    }
}
