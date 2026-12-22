use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn temporal_environment(
        &mut self,
        reference: &TemporalRef,
        depth: usize,
    ) -> Result<Environment, String> {
        let mut environment = self.base_environment();
        for (symbol, value) in &reference.bindings {
            environment[symbol.0] = Some(value.clone());
        }
        for (symbol, value) in &reference.substitutions {
            if self.is_temporal(value) {
                continue;
            }
            let mut nested = self.temporal_environment(value, depth)?;
            let term = self.expr(value.id, depth, &mut nested, "true")?;
            environment[symbol.0] = Some(term);
        }
        Ok(environment)
    }

    pub(super) fn spec_parts(&self) -> (Vec<SymbolId>, Vec<ExprId>, Vec<core::Fairness>) {
        let Some(spec_name) = &self.spec_name else {
            return Default::default();
        };
        self.model
            .symbols
            .iter()
            .enumerate()
            .find_map(|(index, symbol)| match self.definitions[index] {
                Some(DefinitionKind::Spec {
                    constraints,
                    action_constraints,
                    fairness,
                    ..
                }) if symbol.source_name == *spec_name => Some((
                    constraints.clone(),
                    action_constraints.clone(),
                    fairness.clone(),
                )),
                _ => None,
            })
            .unwrap_or_default()
    }

    pub(super) fn has_spec_constraints(&self) -> bool {
        let (constraints, action_constraints, _) = self.spec_parts();
        !constraints.is_empty() || !action_constraints.is_empty()
    }

    pub(super) fn frame_changed(
        &self,
        frame: &[SymbolId],
        before: &[Term],
        after: &[Term],
    ) -> Result<String, String> {
        let frame = frame.iter().copied().collect::<BTreeSet<_>>();
        let mut changes = Vec::new();
        for (index, state) in self.model.states.iter().enumerate() {
            if !frame.contains(state) {
                continue;
            }
            let same = self.state_equal(*state, &before[index].text, &after[index].text)?;
            changes.push(format!("(not {same})"));
        }
        Ok(or(&changes))
    }

    pub(super) fn state_terms(&self, depth: usize) -> Vec<Term> {
        self.model
            .states
            .iter()
            .map(|state| Term {
                text: state_name(*state, depth),
                ty: self.model.symbol(*state).ty.clone().unwrap(),
            })
            .collect()
    }

    pub(super) fn successor_live(
        &mut self,
        writes: &[Term],
        depth: usize,
    ) -> Result<String, String> {
        let (constraints, action_constraints, _) = self.spec_parts();
        let after = WITNESS_DEPTH + 2 * self.next_fresh + 1;
        let before = after - 1;
        self.next_fresh += 1;
        let mut environment = self.base_environment();
        let mut terms = Vec::new();
        for constraint in constraints {
            let Some(DefinitionKind::Value(expression)) = self.definitions[constraint.0] else {
                unreachable!("checked state constraint")
            };
            terms.push(
                self.expr(*expression, after, &mut environment, "true")?
                    .text,
            );
        }
        for constraint in action_constraints {
            terms.push(
                self.expr(constraint, before, &mut environment, "true")?
                    .text,
            );
        }
        let mut bindings = Vec::new();
        for (state, write) in self.model.states.iter().zip(writes) {
            bindings.push(format!("({} {})", state_name(*state, after), write.text));
            bindings.push(format!(
                "({} {})",
                state_name(*state, before),
                state_name(*state, depth)
            ));
        }
        Ok(format!("(let ({}) {})", bindings.join(" "), and(&terms)))
    }

    pub(super) fn bind_fresh(&mut self, pending_start: usize, term: String) -> String {
        let fresh = self.pending.split_off(pending_start);
        if fresh.is_empty() {
            term
        } else {
            let binders = fresh
                .iter()
                .map(|(name, sort)| format!("({name} {sort})"))
                .collect::<Vec<_>>()
                .join(" ");
            format!("(exists ({binders}) {term})")
        }
    }

    pub(super) fn define_live(
        &mut self,
        solver: &mut dyn Solver,
        depth: usize,
    ) -> Result<(), String> {
        let error_start = self.errors.len();
        let observation_start = self.observations.len();
        let (constraints, _, _) = self.spec_parts();
        let mut environment = self.base_environment();
        let mut terms = Vec::new();
        for constraint in constraints {
            let Some(DefinitionKind::Value(expression)) = self.definitions[constraint.0] else {
                unreachable!("checked state constraint")
            };
            terms.push(
                self.expr(*expression, depth, &mut environment, "true")?
                    .text,
            );
        }
        if self.has_action_constraints() {
            terms.push(format!("(not {})", stopped_name(depth)));
        }
        self.declare_pending(solver)?;
        self.errors.truncate(error_start);
        self.observations.truncate(observation_start);
        let name = live_name(depth);
        solver.declare_const(&name, "Bool")?;
        solver.assert(&format!("(=> {name} {})", and(&terms)))
    }
}
