use super::sharing::children;
use super::*;
use std::collections::{BTreeMap, BTreeSet};

impl Lowering<'_> {
    pub(super) fn split_mixed_universal(&mut self, kind: &source::ExprKind) -> Option<TlaId> {
        use source::{Binary, ExprKind, Level};
        use tla::Kind as K;
        let ExprKind::Quant {
            universal: true,
            binder,
            domain,
            value,
        } = *kind
        else {
            return None;
        };
        let body = self.source.expression(value);
        if self.apalache
            || body.effect.base != Level::Temporal
            || !matches!(body.kind, ExprKind::Binary(Binary::And, ..))
        {
            return None;
        }
        let value = self.expression(value);
        let mut pending = vec![value];
        let mut parts = Vec::new();
        let mut memo = BTreeMap::new();
        while let Some(part) = pending.pop() {
            if let K::And(items) = &self.module.expressions[part.0].kind {
                pending.extend(items.iter().rev().copied());
            } else {
                parts.push((part, self.reads_time(part, &mut memo)));
            }
        }
        if !parts.iter().any(|(_, temporal)| *temporal)
            || !parts.iter().any(|(_, temporal)| !temporal)
        {
            return None;
        }
        let domain = self.expression(domain);
        let quantifier = |value| K::Quant {
            universal: true,
            binder,
            domain,
            value,
        };
        let parts = parts
            .into_iter()
            .map(|(part, temporal)| {
                let quantified = self.node(quantifier(part));
                if !temporal {
                    let read = self.force_state_read(part);
                    let read = self.node(quantifier(read));
                    self.quantified_state_reads.insert(quantified.0, read);
                }
                quantified
            })
            .collect();
        Some(self.node(K::And(parts)))
    }

    pub(super) fn record_state_reads(&mut self, property: SymbolId, value: TlaId) {
        let mut parts = Vec::new();
        let mut seen = BTreeSet::new();
        let mut memo = BTreeMap::new();
        self.state_read_parts(value, &mut parts, &mut seen, &mut memo);
        if parts.is_empty() {
            return;
        }
        let generated = self.source.symbol(property).generated_name.clone();
        let operator = format!("reads_{generated}");
        let checks: Vec<_> = parts
            .into_iter()
            .map(|condition| self.force_state_read(condition))
            .collect();
        let body = if let [only] = checks.as_slice() {
            *only
        } else {
            self.node(tla::Kind::And(checks))
        };
        let symbol = self.special(&operator, Some(ValueType::Bool));
        self.define(symbol, vec![], body, false, false);
        self.module.state_reads.push(tla::StateRead {
            property: generated,
            operator,
        });
    }

    fn force_state_read(&mut self, condition: TlaId) -> TlaId {
        if let Some(read) = self.quantified_state_reads.get(&condition.0) {
            return *read;
        }
        let truth = self.truth();
        self.node(tla::Kind::If {
            condition,
            yes: truth,
            no: truth,
        })
    }

    fn state_read_parts(
        &self,
        id: TlaId,
        parts: &mut Vec<TlaId>,
        seen: &mut BTreeSet<usize>,
        memo: &mut BTreeMap<usize, bool>,
    ) {
        use tla::{Binary, Kind as K, Unary};
        if !self.reads_time(id, memo) {
            if !matches!(self.module.expressions[id.0].kind, K::Literal(_)) && seen.insert(id.0) {
                parts.push(id);
            }
            return;
        }
        match self.module.expressions[id.0].kind.clone() {
            K::And(items) | K::Or(items) => {
                for item in items {
                    self.state_read_parts(item, parts, seen, memo);
                }
            }
            K::Binary(Binary::Implies, left, right) => {
                self.state_read_parts(left, parts, seen, memo);
                self.state_read_parts(right, parts, seen, memo);
            }
            K::Unary(Unary::Not, inner) => self.state_read_parts(inner, parts, seen, memo),
            _ => {}
        }
    }

    fn reads_time(&self, id: TlaId, memo: &mut BTreeMap<usize, bool>) -> bool {
        use tla::{Kind as K, Unary};
        if let Some(found) = memo.get(&id.0) {
            return *found;
        }
        memo.insert(id.0, false);
        let mut kind = self.module.expressions[id.0].kind.clone();
        let mut found = matches!(
            kind,
            K::Prime(_)
                | K::After(_)
                | K::Unary(Unary::Always | Unary::Eventually | Unary::Unchanged, _)
                | K::Stutter { .. }
                | K::TemporalStep { .. }
                | K::Fairness { .. }
        );
        if !found {
            let mut inner = Vec::new();
            children(&mut kind, |child| inner.push(*child));
            match &kind {
                K::Name(symbol) => inner.extend(self.definition_values(*symbol)),
                K::Call(function, _) => {
                    if let K::Name(symbol) = self.module.expressions[function.0].kind {
                        inner.extend(self.definition_values(symbol));
                    }
                }
                _ => {}
            }
            found = inner.into_iter().any(|child| self.reads_time(child, memo));
        }
        memo.insert(id.0, found);
        found
    }

    fn definition_values(&self, symbol: SymbolId) -> Vec<TlaId> {
        self.module
            .definitions
            .iter()
            .filter(|definition| definition.name == symbol)
            .map(|definition| definition.value)
            .collect()
    }
}
