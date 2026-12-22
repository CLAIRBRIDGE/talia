use super::*;

impl<'a> Encoder<'a> {
    pub(super) fn constructed_fixed_state(&self, state: SymbolId) -> bool {
        self.fixed_domains[state.0].is_some() && !self.has_action_constraints()
    }

    pub(super) fn fixed_key_terms(&self, state: SymbolId) -> Result<Vec<String>, String> {
        let mut seen = BTreeSet::new();
        let mut unique = Vec::new();
        for key in self.fixed_domains[state.0].as_ref().expect("fixed domain") {
            let term = constant_term(key, self.model)?;
            if seen.insert(term.clone()) {
                unique.push(term);
            }
        }
        Ok(unique)
    }

    pub(super) fn declare_state(
        &mut self,
        solver: &mut dyn Solver,
        depth: usize,
    ) -> Result<(), String> {
        if depth == 0 {
            self.key_slots.clear();
            self.constructed_frames.clear();
        }
        for state in &self.model.states {
            let symbol = self.model.symbol(*state);
            let ty = symbol.ty.as_ref().unwrap();
            let name = state_name(*state, depth);
            if self.constructed_fixed_state(*state) {
                self.constructed_frames.insert(depth);
                let ValueType::Map(key, element) = ty else {
                    unreachable!("fixed-domain state has map type");
                };
                let keys = self.fixed_key_terms(*state)?;
                let key_sort = self.cached_sort(key)?;
                let mut domain = "(store ".repeat(keys.len());
                domain.push_str(&format!("((as const (Array {key_sort} Bool)) false)"));
                for item in &keys {
                    use std::fmt::Write;
                    write!(domain, " {item} true)").unwrap();
                }
                let values = format!("{name}_values");
                solver.declare_const(
                    &values,
                    &format!("(Array {key_sort} {})", self.cached_sort(element)?),
                )?;
                solver.raw(&format!(
                    "(define-fun {name} () {} ({} {values} {domain} {}))",
                    self.cached_sort(ty)?,
                    map_constructor(key, element),
                    keys.len()
                ))?;
            } else {
                solver.declare_const(&name, &self.cached_sort(ty)?)?;
            }
        }
        if self.has_action_constraints() {
            solver.declare_const(&stopped_name(depth), "Bool")?;
        }
        Ok(())
    }

    pub(super) fn has_action_constraints(&self) -> bool {
        self.spec_name.as_ref().is_some_and(|spec_name| {
            self.model
                .symbols
                .iter()
                .position(|symbol| symbol.source_name == *spec_name)
                .is_some_and(|index| {
                    matches!(
                        self.definitions[index],
                        Some(DefinitionKind::Spec { action_constraints, .. })
                            if !action_constraints.is_empty()
                    )
                })
        })
    }

    pub(super) fn constrain_state_types(
        &mut self,
        solver: &mut dyn Solver,
        depth: usize,
        environment: &mut Environment,
    ) -> Result<Vec<ErrorSite>, String> {
        let error_start = self.errors.len();
        for state in &self.model.states {
            let symbol = self.model.symbol(*state);
            let ty = symbol.ty.clone().expect("state type");
            let value = state_name(*state, depth);
            let refinement = self
                .model
                .refinements
                .get(state)
                .cloned()
                .unwrap_or_default();
            let valid =
                self.refinement_predicate(&ty, &refinement, &value, depth, environment, "true")?;
            self.declare_pending(solver)?;
            solver.assert(&valid)?;

            if self.fixed_domains[state.0].is_some() && !self.constructed_fixed_state(*state) {
                solver.assert(&self.fixed_domain_predicate(*state, &value, depth)?)?;
            }
        }
        self.declare_pending(solver)?;
        Ok(self.errors.split_off(error_start))
    }

    pub(super) fn fixed_domain_predicate(
        &self,
        state: SymbolId,
        value: &str,
        depth: usize,
    ) -> Result<String, String> {
        self.proposed_domain_predicate(state, value, depth, None)
    }

    pub(super) fn proposed_domain_predicate(
        &self,
        state: SymbolId,
        value: &str,
        depth: usize,
        candidates: Option<&[String]>,
    ) -> Result<String, String> {
        let ValueType::Map(key, element) = self.model.symbol(state).ty.as_ref().unwrap() else {
            unreachable!("fixed-domain state has map type")
        };
        let domain = format!("({} {value})", map_domain_selector(key, element));
        let size = format!("({} {value})", map_size_selector(key, element));
        let unique = self.fixed_key_terms(state)?;
        if let Some(candidates) = candidates {
            let mut clauses = unique
                .iter()
                .map(|term| format!("(select {domain} {term})"))
                .collect::<Vec<_>>();
            let mut seen = BTreeSet::new();
            for candidate in candidates {
                if unique.contains(candidate) || !seen.insert(candidate) {
                    continue;
                }
                let declared = or(&unique
                    .iter()
                    .map(|key| format!("(= {candidate} {key})"))
                    .collect::<Vec<_>>());
                clauses.push(format!("(=> (select {domain} {candidate}) {declared})"));
            }
            clauses.push(format!("(= {size} {})", unique.len()));
            return Ok(and(&clauses));
        }
        if !key_slots::nested_map(self.model.symbol(state).ty.as_ref().unwrap())
            || self.slots_for(value).is_none()
        {
            let binder = format!("fixed_domain_{}_{}", state.0, depth);
            let member = or(&unique
                .iter()
                .map(|term| format!("(= {binder} {term})"))
                .collect::<Vec<_>>());
            let mut predicates = unique
                .iter()
                .map(|term| format!("(select {domain} {term})"))
                .collect::<Vec<_>>();
            predicates.push(format!(
                "(forall (({binder} {})) (= (select {domain} {binder}) {member}))",
                self.cached_sort(key)?
            ));
            predicates.push(format!("(= {size} {})", unique.len()));
            return Ok(and(&predicates));
        }
        let mut exact = collections::CollectionChain::new(format!(
            "((as const (Array {} Bool)) false)",
            self.cached_sort(key)?
        ));
        for term in &unique {
            exact.store(term, "true", "true");
        }
        let exact = exact.finish();
        Ok(format!(
            "(and (= {domain} {exact}) (= {size} {}))",
            unique.len()
        ))
    }
}
