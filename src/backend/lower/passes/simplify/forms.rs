use super::*;

impl Simplify<'_, '_> {
    pub(super) fn fact_value(
        &mut self,
        rule: &str,
        at: TlaId,
        condition: TlaId,
        value: bool,
        known: &Known,
    ) -> TlaId {
        let origin = self.lowering.module.expressions[at.0].origin.clone();
        if value {
            return self.fact_check(rule, at, condition, known);
        }
        let negated = tla::Kind::Unary(tla::Unary::Not, condition);
        let negated = self.lowering.module.push(negated, &origin);
        let check = self.fact_check(rule, at, negated, known);
        self.replace(at, tla::Kind::Unary(tla::Unary::Not, check))
    }

    pub(super) fn binders(
        &mut self,
        binders: Vec<(SymbolId, TlaId)>,
        known: &Known,
    ) -> (Vec<(SymbolId, TlaId)>, Known, bool) {
        let mut at = *known;
        let mut same = true;
        let mut out = vec![];
        for (binder, domain) in binders {
            let next = self.rewrite(domain, known);
            same &= next == domain;
            self.learn_evaluated(next, &mut at, 32);
            out.push((binder, next));
        }
        for (binder, domain) in &out {
            self.enter_binder(*binder, *domain, &mut at);
        }
        (out, at, same)
    }
}
