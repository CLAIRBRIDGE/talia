use super::*;

impl Lowering<'_> {
    pub(super) fn force_lazy(
        &mut self,
        id: CoreExprId,
        value: TlaId,
        domains: &[CoreExprId],
        body: CoreExprId,
    ) -> TlaId {
        if self.apalache
            || domains.iter().all(|domain| self.eager_set(*domain, 8))
            || self.cannot_fail(body, 16)
        {
            return value;
        }
        if !self.strict_tla {
            let origin = self.source.expression(id).origin.clone();
            let kind = crate::artifact::Unforced::LazyValue;
            self.module.ledger.unforced.push((kind, origin));
            return value;
        }
        let name = self.fresh(self.source.expression(id).ty.clone());
        let read = self.name(name);
        let same = self.equal(read, read);
        let forced = self.if_then_else(same, read, read);
        self.node(tla::Kind::Let {
            bindings: vec![(name, value)],
            value: forced,
        })
    }

    fn cannot_fail(&self, id: CoreExprId, fuel: usize) -> bool {
        use source::{Binary as B, Builtin as F, ExprKind as E, Unary as U};
        if self.total_read(id, 32) {
            return true;
        }
        if fuel == 0 {
            return false;
        }
        let each = |ids: &[CoreExprId]| ids.iter().all(|id| self.cannot_fail(*id, fuel - 1));
        match &self.source.expression(id).kind {
            E::Unary(U::Not, value) => each(&[*value]),
            E::Binary(
                B::Equal
                | B::NotEqual
                | B::Less
                | B::Greater
                | B::LessEqual
                | B::GreaterEqual
                | B::And
                | B::Or
                | B::Implies
                | B::Equivalent,
                left,
                right,
            ) => each(&[*left, *right]),
            E::Builtin(
                F::SetContains | F::SetIsEmpty | F::SetIsSubset | F::MapContains,
                arguments,
            ) => each(arguments),
            E::Quant { domain, value, .. } => each(&[*domain, *value]),
            _ => false,
        }
    }

    fn eager_set(&self, id: CoreExprId, fuel: usize) -> bool {
        use source::{Binary as B, Builtin as F, ExprKind as E, SymbolKind as K};
        if fuel == 0 {
            return false;
        }
        let fuel = fuel - 1;
        match &self.source.expression(id).kind {
            E::Binary(B::Range, ..) | E::Builtin(F::Range | F::SetEmpty | F::SetOf, _) => true,
            E::SetMap { .. } => true,
            E::Builtin(F::SetUnion | F::SetDifference | F::SetIntersect, arguments) => arguments
                .iter()
                .all(|argument| self.eager_set(*argument, fuel)),
            E::Builtin(F::SetRemove | F::SetInsert, arguments) => {
                self.eager_set(arguments[0], fuel)
            }
            E::Name(symbol) => match self.source.symbol(*symbol).kind {
                K::State | K::Parameter => true,
                K::Local => self.key_proofs.binds(*symbol),
                K::Constant | K::Derived => self.source.definitions.iter().any(|definition| {
                    definition.symbol == *symbol
                        && matches!(definition.kind, source::DefinitionKind::Value(value)
                            if self.eager_set(value, fuel))
                }),
                _ => false,
            },
            _ => false,
        }
    }
}
