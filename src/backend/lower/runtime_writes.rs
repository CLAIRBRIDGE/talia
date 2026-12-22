use super::*;
use source::Refinement as R;

fn map_parts(refinement: &R) -> (R, R) {
    match refinement {
        R::Map(key, value) => (key.as_ref().clone(), value.as_ref().clone()),
        _ => (R::None, R::None),
    }
}

impl Lowering<'_> {
    pub(super) fn apalache_write_check(&mut self, check: TlaId) {
        if self.apalache {
            self.runtime.write_checks.push(check);
        }
    }

    pub(super) fn retire_write_checks(&mut self) {
        for check in std::mem::take(&mut self.runtime.write_checks) {
            self.module.expressions[check.0].kind = tla::Kind::Literal(tla::Literal::Bool(true));
        }
    }

    pub(super) fn shared_value(
        &mut self,
        ty: &ValueType,
        value: TlaId,
    ) -> (TlaId, Option<SymbolId>) {
        let simple = matches!(
            self.module.expressions[value.0].kind,
            tla::Kind::Name(_) | tla::Kind::Literal(_)
        );
        if !self.apalache || simple || self.holds_variant(ty, &mut Default::default()) {
            return (value, None);
        }
        let name = self.fresh(ty.clone());
        (self.name(name), Some(name))
    }

    pub(super) fn argument_check(
        &mut self,
        argument: CoreExprId,
        ty: &ValueType,
        refinement: &R,
        value: TlaId,
        label: &str,
    ) -> Option<TlaId> {
        if !self.has_ranges(ty, refinement, &mut Default::default()) || self.empty_value(value) {
            return None;
        }
        let saved = self.origin.clone();
        self.origin = self.source.expression(argument).origin.clone();
        let (read, shared) = self.shared_value(ty, value);
        let within = self.checked_range(ty, refinement, read);
        let within = self.share_value(shared, value, within);
        let message = self.message(&format!("{label} is outside its declared range"));
        let check = self.assertion(within, message);
        self.apalache_write_check(check);
        self.origin = saved;
        Some(check)
    }

    pub(super) fn empty_value(&self, value: TlaId) -> bool {
        match &self.module.expressions[value.0].kind {
            tla::Kind::Set(values) | tla::Kind::Tuple(values) => values.is_empty(),
            tla::Kind::Name(symbol) => self
                .empty_collections
                .iter()
                .any(|(_, empty)| empty == symbol),
            _ => false,
        }
    }

    pub(super) fn primed_write_check(&mut self, message: TextId) {
        let text = self.texts[message.0].clone();
        self.runtime
            .primed_write_checks
            .insert((text, self.origin.clone()));
    }

    pub(super) fn holds_variant(
        &self,
        ty: &ValueType,
        seen: &mut std::collections::BTreeSet<SymbolId>,
    ) -> bool {
        let mut owners = Vec::new();
        ty.any(|ty| {
            if let ValueType::Record(owner) = ty {
                owners.push(*owner);
            }
            false
        });
        owners.into_iter().any(|owner| {
            let Some(record) = self.source.records.get(&owner) else {
                return false;
            };
            record.is_message()
                || (seen.insert(owner)
                    && record
                        .fields
                        .iter()
                        .any(|(_, field)| self.holds_variant(field, seen)))
        })
    }

    pub(super) fn share_value(
        &mut self,
        name: Option<SymbolId>,
        value: TlaId,
        body: TlaId,
    ) -> TlaId {
        let Some(name) = name else {
            return body;
        };
        let shared = self.node(tla::Kind::Let {
            bindings: vec![(name, value)],
            value: body,
        });
        self.runtime.checked_lets.insert(shared.0);
        shared
    }

    pub(super) fn apalache_written_range(
        &mut self,
        write: &source::Write,
        ty: &ValueType,
        refinement: &R,
    ) -> TlaId {
        match write {
            source::Write::Set { value, .. } => {
                let value = self.expression(*value);
                if self.empty_value(value) {
                    return self.truth();
                }
                let (read, shared) = self.shared_value(ty, value);
                let within = self.checked_range(ty, refinement, read);
                self.share_value(shared, value, within)
            }
            source::Write::Uniform {
                binder,
                domain,
                value,
                ..
            } => {
                let ValueType::Map(key_ty, value_ty) = ty else {
                    unreachable!("a uniform write builds a map")
                };
                let (key_ref, value_ref) = map_parts(refinement);
                let domain = self.expression(*domain);
                let mut clauses = vec![];
                if self.has_ranges(key_ty, &key_ref, &mut Default::default()) {
                    let key = self.name(*binder);
                    let within = self.checked_range(key_ty, &key_ref, key);
                    clauses.push(self.all(*binder, domain, within));
                }
                if self.has_ranges(value_ty, &value_ref, &mut Default::default()) {
                    let value = self.expression(*value);
                    let within = self.checked_range(value_ty, &value_ref, value);
                    clauses.push(self.all(*binder, domain, within));
                }
                self.node(tla::Kind::And(clauses))
            }
            source::Write::Entries { entries, .. } => {
                let mut clauses = vec![];
                for entry in entries {
                    let mut level_ty = ty.clone();
                    let mut level = refinement.clone();
                    let mut checks = vec![];
                    for key in &entry.keys {
                        let ValueType::Map(key_ty, value_ty) = level_ty.clone() else {
                            unreachable!("a checked write path reads a map")
                        };
                        let (key_ref, value_ref) = map_parts(&level);
                        if self.has_ranges(&key_ty, &key_ref, &mut Default::default()) {
                            let key = self.expression(*key);
                            checks.push(self.checked_range(&key_ty, &key_ref, key));
                        }
                        level_ty = value_ty.as_ref().clone();
                        level = value_ref;
                    }
                    if self.has_ranges(&level_ty, &level, &mut Default::default()) {
                        let value = self.expression(entry.value);
                        let (read, shared) = self.shared_value(&level_ty, value);
                        let within = self.checked_range(&level_ty, &level, read);
                        checks.push(self.share_value(shared, value, within));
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
                self.node(tla::Kind::And(clauses))
            }
            source::Write::Keep(_) => self.truth(),
        }
    }
}
