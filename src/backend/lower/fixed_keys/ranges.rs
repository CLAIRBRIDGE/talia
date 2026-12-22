use super::*;
use source::{Binary as B, Builtin as F, ExprKind as E, Literal as L, Refinement as R};

mod declared;
mod total;

const FUEL: usize = 32;

type Memo = BTreeMap<(SymbolId, R), bool>;

impl Lowering<'_> {
    pub(in crate::backend::lower) fn range_proofs_on(&self) -> bool {
        self.range_analysis_on() && self.tla_passes.range_proof
    }

    fn range_analysis_on(&self) -> bool {
        !self.apalache && !self.nested && self.proofs_on()
    }

    pub(in crate::backend::lower) fn checked_expression(
        &mut self,
        expression: CoreExprId,
        ty: &ValueType,
        refinement: &R,
        value: TlaId,
        label: &str,
    ) -> TlaId {
        let origin = self.source.expression(expression).origin.clone();
        let mut rule = None;
        if self.range_proofs_on()
            && self.has_ranges(ty, refinement, &mut std::collections::BTreeSet::new())
            && self.proved_in_range(expression, ty, refinement)
        {
            self.module.text_moved = true;
            let saved = std::mem::replace(&mut self.origin, origin.clone());
            let restore = self.removed("range-value", tla::FactClass::State);
            self.origin = saved;
            if !restore {
                return value;
            }
            rule = Some("range-value");
        }
        self.checked_value_fact(ty, refinement, value, label, &origin, rule)
    }

    pub(in crate::backend::lower) fn proved_argument(
        &self,
        argument: CoreExprId,
        ty: &ValueType,
        refinement: &R,
    ) -> bool {
        self.range_proofs_on() && self.argument_cannot_fail(argument, ty, refinement)
    }

    pub(in crate::backend::lower) fn argument_cannot_fail(
        &self,
        argument: CoreExprId,
        ty: &ValueType,
        refinement: &R,
    ) -> bool {
        self.range_analysis_on()
            && self.proved_in_range(argument, ty, refinement)
            && self.total_read(argument, FUEL)
    }

    pub(in crate::backend::lower) fn proved_in_range(
        &self,
        expression: CoreExprId,
        ty: &ValueType,
        refinement: &R,
    ) -> bool {
        self.in_range(expression, ty, refinement, FUEL, &mut Memo::new())
    }

    fn no_ranges(&self, ty: &ValueType, refinement: &R) -> bool {
        !self.has_ranges(ty, refinement, &mut std::collections::BTreeSet::new())
    }

    fn in_range(
        &self,
        id: CoreExprId,
        ty: &ValueType,
        refinement: &R,
        fuel: usize,
        memo: &mut Memo,
    ) -> bool {
        if self.no_ranges(ty, refinement) {
            return true;
        }
        if fuel == 0 {
            return false;
        }
        let fuel = fuel - 1;
        let expression = self.source.expression(id);
        match &expression.kind {
            E::Literal(L::Int(_))
            | E::Unary(source::Unary::Neg, _)
            | E::Binary(B::Add | B::Sub, ..) => self.integer_in_range(id, refinement, fuel),
            E::Name(symbol) => {
                if self.key_proofs.after_expressions.contains(&id) {
                    return false;
                }
                self.name_in_range(*symbol, ty, refinement, fuel, memo)
            }
            E::Index(..) | E::Field(..) | E::Position(..) => {
                !self.key_proofs.after_expressions.contains(&id)
                    && self.declared(id, fuel).is_some_and(|(found, declared)| {
                        self.refines(&found, &declared, ty, refinement, fuel)
                    })
            }
            E::Record(_) | E::Message { .. } => {
                matches!(refinement, R::None)
            }
            E::RecordUpdate { source, .. } => {
                matches!(refinement, R::None) && self.in_range(*source, ty, refinement, fuel, memo)
            }
            E::Map { binders, value } => {
                let [(_, domain)] = binders.as_slice() else {
                    return false;
                };
                let ValueType::Map(key_ty, value_ty) = ty else {
                    return false;
                };
                let (key_ref, value_ref) = map_parts(refinement);
                self.no_ranges(key_ty, &key_ref)
                    && self.total_read(*domain, fuel)
                    && self.total_read(*value, fuel)
                    && self.in_range(*value, value_ty, &value_ref, fuel, memo)
            }
            E::Case { arms, .. } => arms
                .iter()
                .all(|(_, body)| self.in_range(*body, ty, refinement, fuel, memo)),
            E::Tuple(values) => {
                let ValueType::Tuple(types) = ty else {
                    return false;
                };
                let parts = tuple_parts(refinement, types.len());
                values
                    .iter()
                    .zip(types.iter().zip(&parts))
                    .all(|(value, (ty, part))| self.in_range(*value, ty, part, fuel, memo))
            }
            E::Builtin(F::SetEmpty | F::MapEmpty | F::ListEmpty, _) => true,
            E::Builtin(F::SetOf | F::ListOf, values) => {
                let Some((element_ty, element)) = element_parts(ty, refinement) else {
                    return false;
                };
                values
                    .iter()
                    .all(|value| self.in_range(*value, &element_ty, &element, fuel, memo))
            }
            E::Builtin(F::SetRemove | F::SetDifference | F::SetIntersect, arguments) => {
                self.in_range(arguments[0], ty, refinement, fuel, memo)
            }
            E::Builtin(F::SetUnion, arguments) => arguments
                .iter()
                .all(|argument| self.in_range(*argument, ty, refinement, fuel, memo)),
            E::Builtin(F::SetInsert, arguments) => {
                let Some((element_ty, element)) = element_parts(ty, refinement) else {
                    return false;
                };
                self.in_range(arguments[0], ty, refinement, fuel, memo)
                    && self.in_range(arguments[1], &element_ty, &element, fuel, memo)
            }
            _ => false,
        }
    }

    fn integer_in_range(&self, id: CoreExprId, refinement: &R, fuel: usize) -> bool {
        let R::Range { low, high, .. } = refinement else {
            return false;
        };
        let value = self.key_proofs.integer(self.source, id, fuel);
        value
            .min
            .zip(self.key_proofs.integer(self.source, *low, fuel).max)
            .is_some_and(|(value, low)| low <= value)
            && value
                .max
                .zip(self.key_proofs.integer(self.source, *high, fuel).min)
                .is_some_and(|(value, high)| value <= high)
    }

    fn name_in_range(
        &self,
        symbol: SymbolId,
        ty: &ValueType,
        refinement: &R,
        fuel: usize,
        memo: &mut Memo,
    ) -> bool {
        use source::SymbolKind as K;
        let declared = self.source.symbol(symbol);
        if let K::State = declared.kind {
            return self.source.states.contains(&symbol)
                && declared.ty.as_ref().is_some_and(|found| {
                    let own = self
                        .source
                        .refinements
                        .get(&symbol)
                        .cloned()
                        .unwrap_or_default();
                    self.refines(found, &own, ty, refinement, fuel)
                });
        }
        if let Some(domains) = self.key_proofs.domains.get(&symbol) {
            return domains
                .iter()
                .all(|domain| self.set_in_range(*domain, ty, refinement, fuel, memo));
        }
        if let Some(fields) = self.key_proofs.pattern_fields.get(&symbol) {
            return fields
                .iter()
                .all(|(found, own)| self.refines(found, own, ty, refinement, fuel));
        }
        if let Some(value) = self.key_proofs.value(self.source, symbol) {
            return self.in_range(value, ty, refinement, fuel, memo);
        }
        if let K::Parameter = declared.kind {
            return declared.ty.as_ref().is_some_and(|found| {
                let own = self
                    .source
                    .refinements
                    .get(&symbol)
                    .cloned()
                    .unwrap_or_default();
                self.refines(found, &own, ty, refinement, fuel)
            });
        }
        if let Some(arguments) = self.key_proofs.arguments.get(&symbol) {
            let key = (symbol, refinement.clone());
            if let Some(found) = memo.get(&key) {
                return *found;
            }
            memo.insert(key.clone(), false);
            let result = arguments
                .iter()
                .all(|argument| self.in_range(*argument, ty, refinement, fuel, memo));
            memo.insert(key, result);
            return result;
        }
        false
    }

    fn set_in_range(
        &self,
        set: CoreExprId,
        ty: &ValueType,
        refinement: &R,
        fuel: usize,
        memo: &mut Memo,
    ) -> bool {
        if fuel == 0 {
            return false;
        }
        let fuel = fuel - 1;
        match &self.source.expression(set).kind {
            E::Name(symbol) => {
                if let Some(value) = self.key_proofs.value(self.source, *symbol) {
                    return self.set_in_range(value, ty, refinement, fuel, memo);
                }
                self.declared(set, fuel)
                    .and_then(|(found, own)| element_parts(&found, &own))
                    .is_some_and(|(found, own)| self.refines(&found, &own, ty, refinement, fuel))
                    || self.state_subset_in_range(set, *symbol, ty, refinement, fuel, memo)
            }
            E::Binary(B::Range, low, high) => self.range_within(*low, *high, refinement, fuel),
            E::Builtin(F::Range, arguments) => {
                self.range_within(arguments[0], arguments[1], refinement, fuel)
            }
            E::Builtin(F::SetOf, values) => values
                .iter()
                .all(|value| self.in_range(*value, ty, refinement, fuel, memo)),
            E::Builtin(F::SetRemove | F::SetDifference | F::SetIntersect, arguments) => {
                self.set_in_range(arguments[0], ty, refinement, fuel, memo)
            }
            E::Builtin(F::SetUnion, arguments) => arguments
                .iter()
                .all(|argument| self.set_in_range(*argument, ty, refinement, fuel, memo)),
            E::SetFilter { binders, .. } if binders.len() == 1 => {
                self.set_in_range(binders[0].1, ty, refinement, fuel, memo)
            }
            E::Index(..) | E::Field(..) => self
                .declared(set, fuel)
                .and_then(|(found, own)| element_parts(&found, &own))
                .is_some_and(|(found, own)| self.refines(&found, &own, ty, refinement, fuel)),
            _ => false,
        }
    }

    fn state_subset_in_range(
        &self,
        set: CoreExprId,
        state: SymbolId,
        ty: &ValueType,
        refinement: &R,
        fuel: usize,
        memo: &mut Memo,
    ) -> bool {
        matches!(self.source.symbol(state).kind, source::SymbolKind::State)
            && self.source.states.contains(&state)
            && !self.key_proofs.after_expressions.contains(&set)
            && self
                .key_proofs
                .state_subsets
                .get(&state)
                .is_some_and(|targets| {
                    targets
                        .iter()
                        .any(|target| self.set_in_range(*target, ty, refinement, fuel, memo))
                })
    }

    fn range_within(&self, low: CoreExprId, high: CoreExprId, refinement: &R, fuel: usize) -> bool {
        let R::Range {
            low: wanted_low,
            high: wanted_high,
            ..
        } = refinement
        else {
            return false;
        };
        self.bound_at_least(low, *wanted_low, fuel) && self.bound_at_least(*wanted_high, high, fuel)
    }

    fn bound_at_least(&self, big: CoreExprId, small: CoreExprId, fuel: usize) -> bool {
        if self.key_proofs.same(self.source, big, small, fuel) {
            return true;
        }
        let big = self.key_proofs.integer(self.source, big, fuel).min;
        let small = self.key_proofs.integer(self.source, small, fuel).max;
        big.zip(small).is_some_and(|(big, small)| big >= small)
    }

    pub(in crate::backend::lower) fn proved_write(
        &self,
        write: &source::Write,
        ty: &ValueType,
        refinement: &R,
    ) -> bool {
        if !self.range_proofs_on() {
            return false;
        }
        match write {
            source::Write::Keep(_) => true,
            source::Write::Set { value, .. } => self.proved_in_range(*value, ty, refinement),
            source::Write::Uniform { value, .. } => {
                let ValueType::Map(key_ty, value_ty) = ty else {
                    return false;
                };
                let (key_ref, value_ref) = map_parts(refinement);
                self.no_ranges(key_ty, &key_ref)
                    && self.proved_in_range(*value, value_ty, &value_ref)
            }
            source::Write::Entries { entries, .. } => entries.iter().all(|entry| {
                let mut level_ty = ty.clone();
                let mut level = refinement.clone();
                for key in &entry.keys {
                    let ValueType::Map(key_ty, value_ty) = level_ty.clone() else {
                        return false;
                    };
                    let (key_ref, value_ref) = map_parts(&level);
                    if !self.proved_in_range(*key, &key_ty, &key_ref) {
                        return false;
                    }
                    level_ty = value_ty.as_ref().clone();
                    level = value_ref;
                }
                self.proved_in_range(entry.value, &level_ty, &level)
            }),
        }
    }
}

fn map_parts(refinement: &R) -> (R, R) {
    match refinement {
        R::Map(key, value) => (key.as_ref().clone(), value.as_ref().clone()),
        _ => (R::None, R::None),
    }
}

fn tuple_parts(refinement: &R, count: usize) -> Vec<R> {
    match refinement {
        R::Tuple(parts) if parts.len() == count => parts.clone(),
        _ => vec![R::None; count],
    }
}

fn element_parts(ty: &ValueType, refinement: &R) -> Option<(ValueType, R)> {
    match ty {
        ValueType::Set(element) | ValueType::List(element) => {
            let part = match refinement {
                R::Set(part) | R::List(part) => part.as_ref().clone(),
                _ => R::None,
            };
            Some((element.as_ref().clone(), part))
        }
        _ => None,
    }
}
