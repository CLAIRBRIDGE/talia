use super::*;

impl KeyProofs {
    pub(super) fn paths_differ(
        &self,
        model: &source::Model,
        left: &[CoreExprId],
        right: &[CoreExprId],
    ) -> bool {
        use source::ExprKind as E;
        for (a, b) in left.iter().zip(right) {
            let (E::Name(a), E::Name(b)) = (&model.expression(*a).kind, &model.expression(*b).kind)
            else {
                return false;
            };
            if !self.stable(*a) || !self.stable(*b) {
                return false;
            }
            if self.differ(model, *a, *b, 8) {
                return true;
            }
        }
        false
    }

    fn stable(&self, symbol: SymbolId) -> bool {
        self.domains
            .get(&symbol)
            .map_or(self.action_parameters.contains_key(&symbol), |domains| {
                domains.len() == 1
            })
    }

    fn differ(&self, model: &source::Model, a: SymbolId, b: SymbolId, fuel: usize) -> bool {
        if fuel == 0 {
            return false;
        }
        self.excludes(model, a, b)
            || self.excludes(model, b, a)
            || self.arguments_differ(model, a, b, fuel - 1)
    }

    fn excludes(&self, model: &source::Model, binder: SymbolId, other: SymbolId) -> bool {
        use source::{Builtin as B, ExprKind as E};
        let Some([domain]) = self.domains.get(&binder).map(Vec::as_slice) else {
            return false;
        };
        let mut set = *domain;
        loop {
            let E::Builtin(op @ (B::SetDifference | B::SetRemove), args) =
                &model.expression(set).kind
            else {
                return false;
            };
            let removed = match op {
                B::SetRemove => Some(args[1]),
                _ => match &model.expression(args[1]).kind {
                    E::Builtin(B::SetOf, values) if values.len() == 1 => Some(values[0]),
                    _ => None,
                },
            };
            if removed.is_some_and(|removed| {
                matches!(model.expression(removed).kind, E::Name(symbol) if symbol == other)
            }) {
                return true;
            }
            set = args[0];
        }
    }

    fn arguments_differ(
        &self,
        model: &source::Model,
        a: SymbolId,
        b: SymbolId,
        fuel: usize,
    ) -> bool {
        use source::ExprKind as E;
        let (Some((owner, first)), Some((other, second))) = (
            self.action_parameters.get(&a),
            self.action_parameters.get(&b),
        ) else {
            return false;
        };
        if owner != other {
            return false;
        }
        let Some(calls) = self.calls.get(owner) else {
            return false;
        };
        !calls.is_empty()
            && calls.iter().all(|arguments| {
                let (Some(x), Some(y)) = (arguments.get(*first), arguments.get(*second)) else {
                    return false;
                };
                let (E::Name(x), E::Name(y)) =
                    (&model.expression(*x).kind, &model.expression(*y).kind)
                else {
                    return false;
                };
                self.stable(*x) && self.stable(*y) && self.differ(model, *x, *y, fuel)
            })
    }
}
