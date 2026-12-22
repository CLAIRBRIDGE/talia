use super::*;

impl Lowering<'_> {
    pub(in crate::backend::lower) fn drop_proved_pick_guards(&mut self) {
        if self.apalache || !self.proofs_on() {
            return;
        }
        for index in 0..self.module.expressions.len() {
            let tla::Kind::If { condition, yes, no } = self.module.expressions[index].kind else {
                continue;
            };
            let tla::Kind::Quant {
                universal: false,
                binder: outer,
                domain: outer_domain,
                value: outer_value,
            } = self.module.expressions[condition.0].kind
            else {
                continue;
            };
            let tla::Kind::If {
                condition: inner_test,
                yes: chosen,
                ..
            } = self.module.expressions[yes.0].kind
            else {
                continue;
            };
            let tla::Kind::Quant {
                universal: false,
                binder: inner,
                domain: inner_domain,
                value: inner_value,
            } = self.module.expressions[inner_test.0].kind
            else {
                continue;
            };
            let tla::Kind::Choose {
                binder,
                domain,
                predicate,
            } = self.module.expressions[chosen.0].kind
            else {
                continue;
            };
            let module = &self.module;
            if binder == inner
                && same_test(module, domain, inner_domain, None, 64)
                && same_test(module, predicate, inner_value, None, 64)
                && same_test(module, outer_domain, inner_domain, None, 64)
                && same_test(module, outer_value, inner_value, Some((outer, inner)), 64)
            {
                let saved = std::mem::replace(
                    &mut self.origin,
                    self.module.expressions[index].origin.clone(),
                );
                let restore = self.removed("pick-guards", tla::FactClass::Local);
                self.origin = saved;
                if restore {
                    continue;
                }
                self.module.expressions[index].kind = tla::Kind::If {
                    condition,
                    yes: chosen,
                    no,
                };
                let before = crate::backend::rewrites::Before::Input(index);
                self.note_rewrite("pick-guards", before, TlaId(index), || {
                    vec![(condition, condition), (chosen, chosen), (no, no)]
                });
            }
        }
    }

    pub(in crate::backend::lower) fn share_total_pick_filters(&mut self) {
        if self.apalache || !self.proofs_on() {
            return;
        }
        let mut memo = std::collections::HashMap::new();
        let mut rewrites = std::collections::HashMap::new();
        let model = self.source;
        for (index, expression) in model.expressions.iter().enumerate() {
            let source::ExprKind::Builtin(source::Builtin::SetPick, args) = &expression.kind else {
                continue;
            };
            let source::ExprKind::SetFilter { binders, predicate } =
                &self.source.expression(args[0]).kind
            else {
                continue;
            };
            if binders.len() == 1
                && total_predicate(self.source, *predicate, binders[0].0, &mut memo)
                && let Some(id) = self.expressions[index]
            {
                self.note_ledger("pick-filters", tla::FactClass::Static, &expression.origin);
                self.module.ledger.entries.push(tla::Fact {
                    rule: "pick-filters",
                    class: tla::FactClass::Static,
                    origin: expression.origin.clone(),
                    fact: None,
                });
                let entry = self.last_entry();
                rewrites.insert(id.0, (self.source.expression(args[0]).ty.clone(), entry));
            }
        }
        if rewrites.is_empty() {
            return;
        }
        let original = std::mem::take(&mut self.module.expressions);
        let mut remapped = Vec::<TlaId>::with_capacity(original.len());
        let saved = self.origin.clone();
        for (index, mut node) in original.into_iter().enumerate() {
            let old = self.module.rewrites.is_some().then(|| node.kind.clone());
            super::super::sharing::children(&mut node.kind, |child| *child = remapped[child.0]);
            self.origin = node.origin.clone();
            let mut logged = None;
            if let Some((ty, entry)) = rewrites.remove(&index) {
                let tla::Kind::If { yes, no, .. } = node.kind else {
                    unreachable!("filtered pick lowers to guarded CHOOSE")
                };
                let tla::Kind::Choose {
                    binder,
                    domain,
                    predicate,
                } = self.module.expressions[yes.0].kind.clone()
                else {
                    unreachable!("filtered pick success branch")
                };
                let filtered = self.node(tla::Kind::SetFilter {
                    binder,
                    domain,
                    predicate,
                });
                let symbol = self.fresh(ty);
                let name = self.name(symbol);
                let empty = self.node(tla::Kind::Set(vec![]));
                let condition = self.not_equal(name, empty);
                let truth = self.truth();
                let yes = self.node(tla::Kind::Choose {
                    binder,
                    domain: name,
                    predicate: truth,
                });
                let value = self.node(tla::Kind::If { condition, yes, no });
                node.kind = tla::Kind::Let {
                    bindings: vec![(symbol, filtered)],
                    value,
                };
                if let Some(tla::Kind::If {
                    yes: old_yes,
                    no: old_no,
                    ..
                }) = old
                {
                    logged = Some((entry, old_yes, old_no, domain, predicate, no));
                }
            }
            let at = self.module.push(node.kind, &node.origin);
            remapped.push(at);
            if let Some((entry, old_yes, old_no, domain, predicate, no)) = logged {
                let parts = self
                    .input_choose(old_yes)
                    .map(|(old_domain, old_predicate)| {
                        vec![
                            (old_domain, domain),
                            (old_predicate, predicate),
                            (old_no, no),
                        ]
                    });
                let before = crate::backend::rewrites::Before::Input(index);
                self.complete_entry(entry, before, at, || parts.unwrap_or_default());
            }
        }
        for definition in &mut self.module.definitions {
            definition.value = remapped[definition.value.0];
        }
        for value in self.expressions.iter_mut().flatten() {
            *value = remapped[value.0];
        }
        self.origin = saved;
    }
}

fn same_test(
    module: &tla::Module,
    a: TlaId,
    b: TlaId,
    renamed: Option<(SymbolId, SymbolId)>,
    fuel: usize,
) -> bool {
    use tla::Kind as K;
    if a == b {
        return renamed.is_none() || !mentions(module, a, renamed, fuel);
    }
    if fuel == 0 {
        return false;
    }
    let same = |x, y| same_test(module, x, y, renamed, fuel - 1);
    match (&module.expressions[a.0].kind, &module.expressions[b.0].kind) {
        (K::Name(x), K::Name(y)) => {
            x == y && !matches!(renamed, Some((from, _)) if from == *x)
                || matches!(renamed, Some((from, to)) if from == *x && to == *y)
        }
        (K::Literal(tla::Literal::Int(x)), K::Literal(tla::Literal::Int(y))) => x == y,
        (K::Literal(tla::Literal::String(x)), K::Literal(tla::Literal::String(y))) => x == y,
        (K::Binary(x, p, q), K::Binary(y, r, s)) => x == y && same(*p, *r) && same(*q, *s),
        (K::Unary(x, p), K::Unary(y, q)) => x == y && same(*p, *q),
        (K::Index(p, q), K::Index(r, s)) => same(*p, *r) && same(*q, *s),
        (K::Field(p, x), K::Field(q, y)) => x == y && same(*p, *q),
        (K::And(x), K::And(y)) | (K::Or(x), K::Or(y)) | (K::Tuple(x), K::Tuple(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(p, q)| same(*p, *q))
        }
        (K::Record(x), K::Record(y)) => {
            x.len() == y.len()
                && x.iter()
                    .zip(y)
                    .all(|((f, p), (g, q))| f == g && same(*p, *q))
        }
        _ => false,
    }
}

fn mentions(
    module: &tla::Module,
    id: TlaId,
    renamed: Option<(SymbolId, SymbolId)>,
    fuel: usize,
) -> bool {
    let Some((from, to)) = renamed else {
        return false;
    };
    if fuel == 0 {
        return true;
    }
    let mut kind = module.expressions[id.0].kind.clone();
    if let tla::Kind::Name(name) = kind {
        return name == from || name == to;
    }
    let mut found = false;
    super::sharing::children(&mut kind, |child| {
        found = found || mentions(module, *child, renamed, fuel - 1);
    });
    found
}

fn total_predicate(
    model: &source::Model,
    id: CoreExprId,
    binder: SymbolId,
    memo: &mut std::collections::HashMap<(CoreExprId, SymbolId), bool>,
) -> bool {
    if let Some(total) = memo.get(&(id, binder)) {
        return *total;
    }
    crate::stack::maybe_grow(|| {
        use source::{Binary as B, ExprKind as E, SymbolKind as S, Unary as U};
        let total = match &model.expression(id).kind {
            E::Literal(_) => true,
            E::Name(symbol) => {
                *symbol == binder || matches!(model.symbol(*symbol).kind, S::State | S::Parameter)
            }
            E::Unary(U::Not, value) => total_predicate(model, *value, binder, memo),
            E::Binary(
                B::Equal
                | B::NotEqual
                | B::Less
                | B::Greater
                | B::LessEqual
                | B::GreaterEqual
                | B::Equivalent
                | B::And
                | B::Or
                | B::Implies,
                a,
                b,
            ) => {
                total_predicate(model, *a, binder, memo) && total_predicate(model, *b, binder, memo)
            }
            _ => false,
        };
        memo.insert((id, binder), total);
        total
    })
}
