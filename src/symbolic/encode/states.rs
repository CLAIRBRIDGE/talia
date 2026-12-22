use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn encode_base(
        &mut self,
        solver: &mut dyn Solver,
    ) -> Result<Vec<ErrorSite>, String> {
        self.errors.clear();
        self.observations.clear();
        self.declare_state(solver, 0)?;
        if self.has_action_constraints() {
            solver.assert(&format!("(not {})", stopped_name(0)))?;
        }
        let mut environment = self.base_environment();
        for parameter in &self.model.parameters {
            let symbol = self.model.symbol(*parameter);
            if let Some(range) = self
                .model
                .ranges
                .iter()
                .find(|range| range.symbol == *parameter)
            {
                let low = self.expr(range.low, 0, &mut environment, "true")?;
                let high = self.expr(range.high, 0, &mut environment, "true")?;
                let value = parameter_name(*parameter);
                let refinement = core::Refinement::Range {
                    low: range.low,
                    high: range.high,
                    origin: range.origin.clone(),
                };
                let closed = self.scenario[parameter.0].as_ref().and_then(|value| {
                    self.closed_refinement_fits(&refinement, value, &mut HashMap::new())
                });
                self.push_range_site(
                    format!("(and (<= {} {value}) (<= {value} {}))", low.text, high.text),
                    closed,
                    range.origin.clone(),
                    &symbol.source_name,
                );
            }
            let ty = symbol.ty.clone().expect("parameter type");
            if matches!(
                ty,
                ValueType::Record(_)
                    | ValueType::Tuple(_)
                    | ValueType::Set(_)
                    | ValueType::List(_)
                    | ValueType::Map(_, _)
            ) {
                let refinement = self
                    .model
                    .refinements
                    .get(parameter)
                    .cloned()
                    .unwrap_or_default();
                let valid = self.refinement_predicate(
                    &ty,
                    &refinement,
                    &parameter_name(*parameter),
                    0,
                    &mut environment,
                    "true",
                )?;
                let closed = self.scenario[parameter.0].as_ref().and_then(|value| {
                    self.closed_refinement_fits(&refinement, value, &mut HashMap::new())
                });
                let span = self
                    .first_range_origin(&ty, &refinement)
                    .unwrap_or_else(|| symbol.origin.clone());
                self.push_range_site(valid, closed, span, &symbol.source_name);
            }
        }
        self.constant_ranges(&mut environment)?;
        self.assert_assumptions(solver, 0, &mut environment)?;
        let init = self
            .model
            .definitions
            .iter()
            .find_map(|definition| match definition.kind {
                DefinitionKind::Init(body) => Some(body),
                _ => None,
            })
            .expect("checked model has init");
        let paths = self.initial_paths(init, 0, &mut environment, "true")?;
        self.declare_pending(solver)?;
        if paths.is_empty() {
            solver.assert("false")?;
        } else {
            for (index, state) in self.model.states.iter().copied().enumerate() {
                if !self.finite_nested_keys
                    || !key_slots::nested_map(self.model.symbol(state).ty.as_ref().unwrap())
                {
                    continue;
                }
                let Some(fact) = self.slots_for(&paths[0].1[index].text).cloned() else {
                    continue;
                };
                let init_common_slots = paths[1..]
                    .iter()
                    .all(|(_, writes)| self.slots_for(&writes[index].text) == Some(&fact));
                if init_common_slots {
                    self.remember_slots(&state_name(state, 0), Some(fact));
                }
            }
            let clauses = paths
                .into_iter()
                .map(|(condition, writes)| self.path_clause(&condition, &writes, 0, true))
                .collect::<Result<Vec<_>, _>>()?;
            solver.assert(&or(&clauses))?;
        }
        let errors = std::mem::take(&mut self.errors);
        Ok(errors)
    }

    pub(super) fn assert_assumptions(
        &mut self,
        solver: &mut dyn Solver,
        depth: usize,
        environment: &mut Environment,
    ) -> Result<(), String> {
        for definition in &self.model.definitions {
            if let DefinitionKind::Assume(expression) = definition.kind {
                let term = self.expr(expression, depth, environment, "true")?;
                self.declare_pending(solver)?;
                solver.assert(&term.text)?;
            }
        }
        self.declare_pending(solver)
    }

    pub(super) fn encode_step(
        &mut self,
        solver: &mut dyn Solver,
        depth: usize,
    ) -> Result<Vec<ErrorSite>, String> {
        self.errors.clear();
        self.observations.clear();
        self.declare_state(solver, depth + 1)?;
        let selector = action_name(depth);
        self.assertion_actions.clear();
        solver.declare_const(&selector, "Int")?;
        let step = self
            .model
            .symbols
            .iter()
            .position(|symbol| symbol.source_name == "step")
            .map(SymbolId)
            .expect("checked model has step");
        let DefinitionKind::Action { body, .. } = self.definitions[step.0].unwrap() else {
            unreachable!()
        };
        let mut environment = self.base_environment();
        let spec_constraints = self.spec_name.as_ref().and_then(|spec_name| {
            self.model
                .symbols
                .iter()
                .position(|symbol| symbol.source_name == *spec_name)
                .and_then(|index| match self.definitions[index] {
                    Some(DefinitionKind::Spec {
                        constraints,
                        action_constraints,
                        ..
                    }) => Some((constraints.clone(), action_constraints.clone())),
                    _ => None,
                })
        });
        let mut step_constraints = Vec::new();
        let mut action_terms = Vec::new();
        if let Some((constraints, action_constraints)) = spec_constraints {
            for constraint in constraints {
                let Some(DefinitionKind::Value(expression)) = self.definitions[constraint.0] else {
                    unreachable!("checked state constraint")
                };
                step_constraints.push(
                    self.expr(*expression, depth, &mut environment, "true")?
                        .text,
                );
            }
            if !action_constraints.is_empty() {
                let authored = format!("(not (= {selector} 0))");
                for constraint in action_constraints {
                    action_terms.push(
                        self.expr(constraint, depth, &mut environment, &authored)?
                            .text,
                    );
                }
            }
        }
        if !action_terms.is_empty() {
            step_constraints.push(format!("(not {})", stopped_name(depth)));
            step_constraints.push(format!(
                "(= {} (not {}))",
                stopped_name(depth + 1),
                and(&action_terms)
            ));
        }
        let step_constraint = (!step_constraints.is_empty()).then(|| and(&step_constraints));
        let paths = self.action_paths(
            *body,
            depth,
            &mut environment,
            "true",
            Leaf {
                symbol: step,
                arguments: vec![],
            },
        )?;
        self.declare_pending(solver)?;
        let mut stutter = self.stutter_clause(depth);
        if !action_terms.is_empty() {
            stutter = and(&[
                stutter,
                format!("(= {} {})", stopped_name(depth + 1), stopped_name(depth)),
            ]);
        }
        let mut clauses = vec![stutter];
        let mut facts = if self.finite_nested_keys {
            self.model
                .states
                .iter()
                .map(|state| self.slots_for(&state_name(*state, depth)).cloned())
                .collect::<Vec<_>>()
        } else {
            Vec::new()
        };
        for path in paths {
            let id = self.next_action;
            self.next_action += 1;
            for (current, proposed) in facts.iter_mut().zip(&path.writes) {
                *current = match (current.as_ref(), self.slots_for(&proposed.text)) {
                    (Some(current), Some(proposed)) => Some(key_slots::KeySlots::choose(
                        &format!("(= {selector} {id})"),
                        proposed,
                        current,
                    )),
                    _ => None,
                };
            }
            let symbol = self.model.symbol(path.leaf.symbol);
            let parameters = symbol
                .signature
                .as_ref()
                .map(|signature| signature.parameters.as_slice())
                .unwrap_or(&[])
                .iter()
                .zip(path.leaf.arguments.iter())
                .map(|(parameter, value)| {
                    (
                        self.model.symbol(*parameter).source_name.clone(),
                        value.clone(),
                    )
                })
                .collect();
            self.actions.insert(
                id,
                ActionMeta {
                    name: symbol.source_name.clone(),
                    source: symbol.origin.clone(),
                    parameters,
                },
            );
            if let Some(assertion) = path.assertion {
                self.assertion_actions
                    .entry(assertion)
                    .or_default()
                    .push(id);
            }
            let mut relation = self.path_clause(&path.condition, &path.writes, depth + 1, true)?;
            if let Some(constraint) = &step_constraint {
                relation = and(&[constraint.clone(), relation]);
            }
            clauses.push(and(&[format!("(= {selector} {id})"), relation]));
        }
        let transition = or(&clauses);
        self.equality_budget.add_stores(&transition);
        solver.assert(&transition)?;
        for (state, fact) in self.model.states.iter().copied().zip(facts) {
            self.remember_slots(&state_name(state, depth + 1), fact);
        }
        Ok(std::mem::take(&mut self.errors))
    }

    pub(super) fn declare_pending(&mut self, solver: &mut dyn Solver) -> Result<(), String> {
        for (name, ty) in self.pending.take() {
            solver.declare_const(&name, &ty)?;
        }
        for definition in std::mem::take(&mut self.pending_definitions) {
            solver.raw(&definition)?;
        }
        self.written.flushed();
        for assertion in std::mem::take(&mut self.pending_assertions) {
            self.equality_budget.add_stores(&assertion);
            solver.assert(&assertion)?;
        }
        Ok(())
    }
}
