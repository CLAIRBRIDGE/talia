use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ExactKeys {
    pub(super) keys: Vec<Constant>,
    pub(super) row: Option<Box<Self>>,
}

impl ExactKeys {
    pub(super) fn new(mut keys: Vec<Constant>, row: Option<Self>) -> Self {
        keys.sort();
        keys.dedup();
        Self {
            keys,
            row: row.map(Box::new),
        }
    }

    fn written(self, key: Constant, row: Option<Self>, fixed: bool) -> Self {
        let mut keys = self.keys;
        if !fixed {
            keys.push(key);
        }
        let common_row = self.row.filter(|old| Some(old.as_ref()) == row.as_ref());
        Self::new(keys, common_row.map(|row| *row))
    }

    fn selected(&self, key: &Constant) -> Option<Self> {
        if !self.keys.contains(key) {
            return None;
        }
        self.row.as_deref().cloned()
    }

    fn joined(self, other: Self) -> Option<Self> {
        (self == other).then_some(self)
    }
}

impl<'a> Encoder<'a> {
    pub(super) fn set_refinement_predicate(
        &mut self,
        element: &ValueType,
        refinement: &core::Refinement,
        set: &str,
        depth: usize,
        environment: &mut Environment,
        active: &str,
    ) -> Result<String, String> {
        if unconstrained(element, refinement) {
            return Ok("true".into());
        }
        let name = format!("refine_{}", self.next_fresh);
        self.next_fresh += 1;
        let predicate =
            self.refinement_predicate(element, refinement, &name, depth, environment, active)?;
        Ok(format!(
            "(forall (({name} {})) (=> (select {set} {name}) {predicate}))",
            self.cached_sort(element)?
        ))
    }

    fn authored_key(&self, id: ExprId) -> Option<Constant> {
        match &self.model.expression(id).kind {
            ExprKind::Literal(Literal::Int(n)) => Some(Constant::Int(n.clone())),
            _ => None,
        }
    }

    fn authored_key_list(&self, id: ExprId) -> Option<Vec<Constant>> {
        let (lo, hi) = match &self.model.expression(id).kind {
            ExprKind::Binary(Binary::Range, lo, hi) => (*lo, *hi),
            ExprKind::Builtin(Builtin::Range, args) => (*args.first()?, *args.get(1)?),
            _ => return None,
        };
        let (Some(Constant::Int(lo)), Some(Constant::Int(hi))) =
            (self.authored_key(lo), self.authored_key(hi))
        else {
            return None;
        };
        let (lo, hi): (i64, i64) = (lo.parse().ok()?, hi.parse().ok()?);
        (hi.saturating_sub(lo) < MAX_FINITE_DOMAIN as i64)
            .then(|| (lo..=hi).map(|k| Constant::Int(k.to_string())).collect())
    }

    pub(super) fn authored_map_keys(&self, id: ExprId, fuel: usize) -> Option<ExactKeys> {
        let fuel = fuel.checked_sub(1)?;
        match &self.model.expression(id).kind {
            ExprKind::Map { binders, value } => {
                let [(_, domain)] = binders.as_slice() else {
                    return None;
                };
                Some(ExactKeys::new(
                    self.authored_key_list(*domain)?,
                    self.authored_map_keys(*value, fuel),
                ))
            }
            ExprKind::MapLiteral(entries) => {
                let keys = entries
                    .iter()
                    .map(|(key, _)| self.authored_key(*key))
                    .collect::<Option<Vec<_>>>()?;
                let row = entries
                    .iter()
                    .map(|(_, value)| self.authored_map_keys(*value, fuel))
                    .reduce(|left, right| left?.joined(right?))
                    .flatten();
                Some(ExactKeys::new(keys, row))
            }
            ExprKind::MapUpdate {
                source,
                entries,
                fixed,
            } => {
                let mut fact = self.authored_map_keys(*source, fuel)?;
                for (key, value) in entries {
                    fact = fact.written(
                        self.authored_key(*key)?,
                        self.authored_map_keys(*value, fuel),
                        *fixed,
                    );
                }
                Some(fact)
            }
            ExprKind::Index(map, key) => self
                .authored_map_keys(*map, fuel)?
                .selected(&self.authored_key(*key)?),
            ExprKind::Case { arms, .. } if matches!(arms.last(), Some((Pattern::Otherwise, _))) => {
                arms.iter()
                    .map(|(_, value)| self.authored_map_keys(*value, fuel))
                    .reduce(|left, right| left?.joined(right?))
                    .flatten()
            }
            _ => None,
        }
    }

    pub(super) fn known_map_keys(&self, id: ExprId) -> Option<Vec<Constant>> {
        let expression = self.model.expression(id);
        match &expression.kind {
            ExprKind::Name(symbol) | ExprKind::Prime(symbol) => {
                if let Some(keys) = &self.fixed_domains[symbol.0] {
                    return Some(keys.clone());
                }
                if let Some(source) = self.domain_sources[symbol.0]
                    && source != id
                {
                    return self.known_map_keys(source);
                }
                match self.definitions[symbol.0] {
                    Some(DefinitionKind::Value(value)) => self.known_map_keys(*value),
                    _ => None,
                }
            }
            ExprKind::After(value) => self.known_map_keys(*value),
            ExprKind::MapUpdate {
                source,
                fixed: true,
                ..
            } => self.known_map_keys(*source),
            ExprKind::Map { binders, .. } => {
                let [(_, domain)] = binders.as_slice() else {
                    return None;
                };
                match self.constant(*domain, &mut HashMap::new()) {
                    Ok(Constant::Set(_, keys)) => Some(keys),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn equal_with_keys(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
        left: &str,
        right: &str,
        keys: Option<&[Constant]>,
    ) -> Result<String, String> {
        let (Some(keys), ValueType::Map(key, value)) = (keys, ty) else {
            return self.equal_refined(ty, refinement, left, right);
        };
        let inner = key_slots::value_refinement(refinement);
        let domain = map_domain_selector(key, value);
        let values = map_values_selector(key, value);
        let mut terms = vec![format!("(= ({domain} {left}) ({domain} {right}))")];
        for item in keys {
            let item = constant_term(item, self.model)?;
            terms.push(self.equal_under_keys(
                value,
                &inner,
                &format!("(select ({values} {left}) {item})"),
                &format!("(select ({values} {right}) {item})"),
                keys.len(),
            )?);
        }
        Ok(and(&terms))
    }

    pub(super) fn equal_with_exact_keys(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
        left: &str,
        right: &str,
        facts: &ExactKeys,
    ) -> Result<String, String> {
        self.exact_keys_under(ty, refinement, left, right, facts, 1)
    }

    fn exact_keys_under(
        &self,
        ty: &ValueType,
        refinement: &core::Refinement,
        left: &str,
        right: &str,
        facts: &ExactKeys,
        above: usize,
    ) -> Result<String, String> {
        let ValueType::Map(key, value) = ty else {
            return self.equal_refined(ty, refinement, left, right);
        };
        let inner = key_slots::value_refinement(refinement);
        let domain = map_domain_selector(key, value);
        let values = map_values_selector(key, value);
        let mut terms = vec![format!("(= ({domain} {left}) ({domain} {right}))")];
        let keys = above.saturating_mul(facts.keys.len());
        for item in &facts.keys {
            let text = constant_term(item, self.model)?;
            let a = format!("(select ({values} {left}) {text})");
            let b = format!("(select ({values} {right}) {text})");
            terms.push(if let Some(row) = facts.selected(item) {
                self.exact_keys_under(value, &inner, &a, &b, &row, keys)?
            } else {
                self.equal_under_keys(value, &inner, &a, &b, keys)?
            });
        }
        Ok(and(&terms))
    }

    pub(super) fn state_equal(
        &self,
        state: SymbolId,
        left: &str,
        right: &str,
    ) -> Result<String, String> {
        let ty = self.model.symbol(state).ty.as_ref().expect("state type");
        let refinement = self
            .model
            .refinements
            .get(&state)
            .cloned()
            .unwrap_or_default();
        if let Some(slots) = self
            .comparable_slots(ty, left)
            .or_else(|| self.comparable_slots(ty, right))
        {
            return self.compare_slots(ty, &refinement, left, right, slots);
        }
        let keys = self.fixed_domains[state.0].as_deref();
        self.equal_with_keys(ty, &refinement, left, right, keys)
    }
}

pub(super) fn unconstrained(ty: &ValueType, refinement: &core::Refinement) -> bool {
    use crate::backend::core::Refinement as R;
    match (refinement, ty) {
        (R::None, ValueType::Record(_) | ValueType::List(_) | ValueType::Map(..)) => false,
        (R::None, ValueType::Tuple(elements)) => elements
            .iter()
            .all(|element| unconstrained(element, &R::None)),
        (R::None, ValueType::Set(element)) => unconstrained(element, &R::None),
        (R::None, _) => true,
        (R::Tuple(parts), ValueType::Tuple(elements)) => {
            parts.len() == elements.len()
                && elements
                    .iter()
                    .zip(parts)
                    .all(|(element, part)| unconstrained(element, part))
        }
        (R::Set(element_refinement), ValueType::Set(element)) => {
            unconstrained(element, element_refinement)
        }
        _ => false,
    }
}

#[cfg(test)]
mod exact_tests {
    use super::*;
    use crate::symbolic::encode::{probe_tests::expression, tests::compile};

    fn int(n: i64) -> Constant {
        Constant::Int(n.to_string())
    }

    fn keys(items: &[i64]) -> ExactKeys {
        ExactKeys::new(items.iter().copied().map(int).collect(), None)
    }

    #[test]
    fn initialization_reads_the_authored_domain() {
        let (checked, compilation) = compile(
            "state m: Map(Int, Int)\ninit { m = {k in 1..3 |-> k} }\nstep { next {} }\nspec main {}\n",
        );
        let model = &compilation.source;
        let bounds = crate::backend::list_bounds::analyze(model, Some(1)).unwrap();
        let encoder = Encoder::new(model, &checked, "", &bounds).unwrap();
        let (index, _) = model
            .expressions
            .iter()
            .enumerate()
            .find(|(_, term)| matches!(term.kind, ExprKind::Map { .. }))
            .unwrap();
        assert_eq!(
            encoder.authored_map_keys(ExprId(index), 32),
            Some(keys(&[1, 2, 3]))
        );
    }

    #[test]
    fn growable_write_adds_the_written_key() {
        assert_eq!(keys(&[1, 2]).written(int(4), None, false), keys(&[1, 2, 4]));
    }

    #[test]
    fn fixed_write_keeps_the_domain() {
        assert_eq!(keys(&[1, 2]).written(int(2), None, true), keys(&[1, 2]));
    }

    #[test]
    fn present_outer_key_selects_the_row() {
        let outer = ExactKeys::new(vec![int(1), int(2)], Some(keys(&[3, 4])));
        assert_eq!(outer.selected(&int(2)), Some(keys(&[3, 4])));
        assert_eq!(outer.selected(&int(0)), None);
    }

    #[test]
    fn symbolic_outer_key_requires_a_membership_proof() {
        let (checked, mut compilation) = compile(
            "state i: Int\nstate m: Map(Int, Map(Int, Int))\ninit {\n i = 1\n m = {j in 1..2 |-> {k in 3..4 |-> k}}\n}\nstep { next {} }\nspec main {}\n",
        );
        let model = &mut compilation.source;
        let i = model
            .symbols
            .iter()
            .position(|symbol| symbol.source_name == "i")
            .unwrap();
        let outer = model.expressions.iter().position(|term| {
            matches!(term.kind, ExprKind::Map { .. }) &&
                matches!(&term.ty, ValueType::Map(_, value) if matches!(value.as_ref(), ValueType::Map(..)))
        }).unwrap();
        let outer = ExprId(outer);
        let ValueType::Map(_, row) = model.expression(outer).ty.clone() else {
            unreachable!()
        };
        let symbolic = expression(model, ExprKind::Name(SymbolId(i)), ValueType::Int);
        let selected = expression(model, ExprKind::Index(outer, symbolic), (*row).clone());
        let bounds = crate::backend::list_bounds::analyze(model, Some(1)).unwrap();
        let encoder = Encoder::new(model, &checked, "", &bounds).unwrap();
        assert!(encoder.authored_map_keys(outer, 32).is_some());
        assert_eq!(encoder.authored_map_keys(selected, 32), None);
    }

    #[test]
    fn equal_branch_domains_join() {
        assert_eq!(keys(&[2, 1]).joined(keys(&[1, 2])), Some(keys(&[1, 2])));
    }

    #[test]
    fn different_branch_domains_keep_the_quantifier() {
        assert_eq!(keys(&[1, 2]).joined(keys(&[2, 3])), None);
    }

    #[test]
    fn comparison_checks_the_added_key_even_when_both_domains_grew() {
        let (checked, compilation) =
            compile("state m: Map(Int, Int)\ninit { m = {:} }\nstep { next {} }\nspec main {}\n");
        let model = &compilation.source;
        let bounds = crate::backend::list_bounds::analyze(model, Some(1)).unwrap();
        let mut encoder = Encoder::new(model, &checked, "", &bounds).unwrap();
        let ty = ValueType::Map(Arc::new(ValueType::Int), Arc::new(ValueType::Int));
        let mut solver =
            SmtSolver::start(&Backend::configured().unwrap(), 10_000, 2048, false).unwrap();
        encoder.declare_prelude(&mut solver).unwrap();
        let domain = "(store ((as const (Array Int Bool)) false) 4 true)";
        let a = format!("(M_I_I ((as const (Array Int Int)) 0) {domain} 1)");
        let b = format!("(M_I_I (store ((as const (Array Int Int)) 0) 4 1) {domain} 1)");
        let facts = keys(&[]).written(int(4), None, false);
        let eq = encoder
            .equal_with_exact_keys(&ty, &core::Refinement::None, &a, &b, &facts)
            .unwrap();
        solver.assert(&eq).unwrap();
        assert_eq!(solver.check_sat().unwrap(), Sat::Unsat);
    }

    fn three_levels() -> (
        ValueType,
        crate::check::Checked,
        crate::backend::Compilation,
    ) {
        let (checked, compilation) =
            compile("state m: Map(Int, Int)\ninit { m = {:} }\nstep { next {} }\nspec main {}\n");
        let inner = ValueType::Map(Arc::new(ValueType::Bool), Arc::new(ValueType::Int));
        let row = ValueType::Map(Arc::new(ValueType::Int), Arc::new(inner));
        (
            ValueType::Map(Arc::new(ValueType::Int), Arc::new(row)),
            checked,
            compilation,
        )
    }

    #[test]
    fn exact_keys_count_the_copies_over_every_level_above() {
        let (ty, checked, compilation) = three_levels();
        let model = &compilation.source;
        let bounds = crate::backend::list_bounds::analyze(model, Some(1)).unwrap();
        let encoder = Encoder::new(model, &checked, "", &bounds).unwrap();
        let facts = |outer: &[i64]| {
            ExactKeys::new(outer.iter().copied().map(int).collect(), Some(keys(&[3])))
        };
        let four = encoder
            .equal_with_exact_keys(&ty, &core::Refinement::None, "a", "b", &facts(&[1, 2]))
            .unwrap();
        let six = encoder
            .equal_with_exact_keys(&ty, &core::Refinement::None, "a", "b", &facts(&[1, 2, 4]))
            .unwrap();
        assert!(
            !four.contains("map_eq_"),
            "2 x 1 x 2 copies are written out"
        );
        assert!(
            six.contains("map_eq_Map_B_I"),
            "3 x 1 x 2 copies keep the quantifier"
        );
    }

    #[test]
    fn slots_count_the_copies_over_every_level_above() {
        use crate::symbolic::encode::key_slots::KeySlots;
        let (ty, checked, compilation) = three_levels();
        let model = &compilation.source;
        let bounds = crate::backend::list_bounds::analyze(model, Some(1)).unwrap();
        let encoder = Encoder::new(model, &checked, "", &bounds).unwrap();
        let facts = |outer: &[&str]| {
            let mut rows = KeySlots::default();
            rows.empty_row_slots(outer.iter().copied());
            let mut row = KeySlots::default();
            row.insert("3", "true");
            for key in outer {
                rows.insert(key, "true");
                rows.write(&[key], Some(&row), true, "true");
            }
            rows
        };
        let four = encoder
            .compare_slots(&ty, &core::Refinement::None, "a", "b", &facts(&["1", "2"]))
            .unwrap();
        let six = encoder
            .compare_slots(
                &ty,
                &core::Refinement::None,
                "a",
                "b",
                &facts(&["1", "2", "4"]),
            )
            .unwrap();
        assert!(
            !four.contains("map_eq_"),
            "2 x 1 x 2 copies are written out"
        );
        assert!(
            six.contains("map_eq_Map_B_I"),
            "3 x 1 x 2 copies keep the quantifier"
        );
    }
}
