use super::*;

impl Lowering<'_> {
    pub(in crate::backend::lower) fn written_entries_in_range(
        &mut self,
        ty: &ValueType,
        refinement: &source::Refinement,
        written: TlaId,
        entries: &[source::Entry],
    ) -> TlaId {
        use source::Refinement as R;
        let mut clauses = vec![];
        for entry in entries {
            let mut item = written;
            let mut level_ty = ty.clone();
            let mut level = refinement.clone();
            let mut checks = vec![];
            for key in &entry.keys {
                let ValueType::Map(key_ty, value_ty) = level_ty.clone() else {
                    unreachable!("a checked write path reads a map")
                };
                let (key_ref, value_ref) = match &level {
                    R::Map(key, value) => (key.as_ref().clone(), value.as_ref().clone()),
                    _ => (R::None, R::None),
                };
                let key = self.expression(*key);
                if self.has_ranges(&key_ty, &key_ref, &mut std::collections::BTreeSet::new()) {
                    checks.push(self.range_predicate(&key_ty, &key_ref, key));
                }
                item = self.node(tla::Kind::Index(item, key));
                level_ty = value_ty.as_ref().clone();
                level = value_ref;
            }
            if self.has_ranges(&level_ty, &level, &mut std::collections::BTreeSet::new()) {
                checks.push(self.range_predicate(&level_ty, &level, item));
            }
            if checks.is_empty() {
                continue;
            }
            let check = self.node(tla::Kind::And(checks));
            clauses.push(match entry.guard {
                Some(guard) => {
                    let guard = self.expression(guard);
                    self.implies(guard, check)
                }
                None => check,
            });
        }
        self.module.text_moved = true;
        match clauses.as_slice() {
            [one] => *one,
            _ => self.node(tla::Kind::And(clauses)),
        }
    }

    pub(in crate::backend::lower) fn checked_value(
        &mut self,
        ty: &ValueType,
        refinement: &source::Refinement,
        value: TlaId,
        label: &str,
        origin: &ast::Span,
    ) -> TlaId {
        self.checked_value_fact(ty, refinement, value, label, origin, None)
    }

    pub(in crate::backend::lower) fn checked_value_fact(
        &mut self,
        ty: &ValueType,
        refinement: &source::Refinement,
        value: TlaId,
        label: &str,
        origin: &ast::Span,
        rule: Option<&str>,
    ) -> TlaId {
        if !self.has_ranges(ty, refinement, &mut std::collections::BTreeSet::new())
            || (self.apalache && self.empty_value(value))
        {
            return value;
        }
        let saved = self.origin.clone();
        self.origin = origin.clone();
        let (read, shared) = self.shared_value(ty, value);
        let predicate = self.checked_range(ty, refinement, read);
        let message = self.message(&format!("{label} is outside its declared range"));
        let message = match rule {
            Some(rule) => self.as_fact(rule, message),
            None => message,
        };
        let assertion = self.assertion(predicate, message);
        let fallback = self.default_value(ty);
        let checked = self.if_then_else(assertion, read, fallback);
        let checked = self.share_value(shared, value, checked);
        self.origin = saved;
        checked
    }
}
