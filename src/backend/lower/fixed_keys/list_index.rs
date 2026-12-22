use super::*;

impl KeyProofs {
    pub(in crate::backend::lower) fn list_index(
        &self,
        model: &source::Model,
        expression: CoreExprId,
        sequence: CoreExprId,
        key: CoreExprId,
    ) -> bool {
        self.list_index_inner(
            model,
            sequence,
            key,
            !self.after_expressions.contains(&expression),
            64,
        )
    }

    fn list_index_inner(
        &self,
        model: &source::Model,
        sequence: CoreExprId,
        key: CoreExprId,
        allow_binders: bool,
        fuel: usize,
    ) -> bool {
        use source::{Builtin as B, ExprKind as E};
        if fuel == 0 {
            return false;
        }
        match &model.expression(key).kind {
            E::Name(symbol) => {
                if let Some(domains) = self.domains.get(symbol) {
                    if !allow_binders {
                        return false;
                    }
                    return domains
                        .iter()
                        .all(|domain| self.index_domain(model, sequence, *domain, fuel - 1));
                }
                self.values.get(symbol).is_some_and(|value| {
                    self.list_index_inner(model, sequence, *value, allow_binders, fuel - 1)
                })
            }
            E::Builtin(B::SetPick, args) => self.index_domain(model, sequence, args[0], fuel - 1),
            _ => false,
        }
    }

    fn index_domain(
        &self,
        model: &source::Model,
        sequence: CoreExprId,
        domain: CoreExprId,
        fuel: usize,
    ) -> bool {
        use source::{Binary as B, Builtin as F, ExprKind as E, Literal as L};
        if fuel == 0 {
            return false;
        }
        let (low, high) = match &model.expression(domain).kind {
            E::Name(symbol) => {
                return self
                    .values
                    .get(symbol)
                    .is_some_and(|value| self.index_domain(model, sequence, *value, fuel - 1));
            }
            E::SetFilter { binders, .. } if binders.len() == 1 => {
                return self.index_domain(model, sequence, binders[0].1, fuel - 1);
            }
            E::Builtin(F::SetDifference | F::SetRemove | F::SetIntersect, args) => {
                return self.index_domain(model, sequence, args[0], fuel - 1);
            }
            E::Binary(B::Range, low, high) => (*low, *high),
            E::Builtin(F::Range, args) => (args[0], args[1]),
            _ => return false,
        };
        if !matches!(&model.expression(low).kind, E::Literal(L::Int(v)) if v == "0") {
            return false;
        }
        let E::Binary(B::Sub, length, one) = model.expression(high).kind else {
            return false;
        };
        matches!(&model.expression(one).kind, E::Literal(L::Int(v)) if v == "1")
            && matches!(&model.expression(length).kind, E::Builtin(F::ListLength, args)
                if self.same(model, args[0], sequence, 64))
    }
}
