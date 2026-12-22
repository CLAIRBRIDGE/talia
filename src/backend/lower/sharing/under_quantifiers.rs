use super::*;
use crate::backend::rewrites::Before;

impl Lowering<'_> {
    pub(super) fn share_under_quantifiers(
        &mut self,
        candidates: &BTreeMap<usize, ValueType>,
        definitions: &[usize],
    ) -> Vec<(usize, usize)> {
        let mut copies = vec![];
        let mut edges = Vec::new();
        let mut free: Vec<BTreeSet<SymbolId>> = Vec::new();
        for index in 0..self.module.expressions.len() {
            graph_row(&self.module.expressions[index].kind, &mut edges, &mut free);
        }
        let mut order = vec![];
        let mut seen = BTreeSet::new();
        for definition in definitions {
            let root = self.module.definitions[*definition].value.0;
            post_order(root, &edges, &mut seen, &mut order);
        }
        for quantifier in order {
            let tla::Kind::Quant { binder, value, .. } = self.module.expressions[quantifier].kind
            else {
                continue;
            };
            let mut body = vec![];
            post_order(value.0, &edges, &mut BTreeSet::new(), &mut body);
            let mut uses = BTreeMap::<usize, usize>::new();
            let mut locals = BTreeSet::new();
            for id in &body {
                locals.extend(bound(&self.module.expressions[*id].kind));
                for child in &edges[*id] {
                    *uses.entry(*child).or_default() += 1;
                }
            }
            let selected = body
                .iter()
                .copied()
                .filter(|id| {
                    uses.get(id).is_some_and(|uses| *uses > 1)
                        && candidates.contains_key(id)
                        && !edges[*id].is_empty()
                        && free[*id].contains(&binder)
                        && free[*id].is_disjoint(&locals)
                })
                .collect::<BTreeSet<_>>();
            if selected.is_empty() {
                continue;
            }
            self.begin_pass("let-share-quantifiers");
            let mut rewritten = BTreeMap::new();
            let mut bindings = vec![];
            for id in body {
                let node = self.module.expressions[id].clone();
                let mut kind = node.kind.clone();
                let mut changed = false;
                children(&mut kind, |child| {
                    let next = rewritten[&child.0];
                    changed |= next != child.0;
                    *child = TlaId(next);
                });
                let at = if !changed {
                    id
                } else {
                    graph_row(&kind, &mut edges, &mut free);
                    let at = self.module.push(kind, &node.origin).0;
                    copies.push((id, at));
                    at
                };
                let replacement = if selected.contains(&id) {
                    let symbol = self.fresh(candidates[&id].clone());
                    bindings.push((symbol, TlaId(at)));
                    let name = tla::Kind::Name(symbol);
                    graph_row(&name, &mut edges, &mut free);
                    let name = self.module.push(name, &node.origin);
                    self.note_rewrite("let-share", Before::Output(at), name, Vec::new);
                    name.0
                } else {
                    at
                };
                rewritten.insert(id, replacement);
            }
            self.module.text_moved = true;
            let inner = TlaId(rewritten[&value.0]);
            let wrapped = tla::Kind::Let {
                bindings,
                value: inner,
            };
            graph_row(&wrapped, &mut edges, &mut free);
            let origin = self.module.expressions[value.0].origin.clone();
            let wrapped = self.module.push(wrapped, &origin);
            self.note_rewrite("let-share", Before::Output(inner.0), wrapped, Vec::new);
            if let tla::Kind::Quant { value, .. } = &mut self.module.expressions[quantifier].kind {
                *value = wrapped;
            }
            edges[quantifier] = {
                let mut kind = self.module.expressions[quantifier].kind.clone();
                let mut ids = vec![];
                children(&mut kind, |id| ids.push(id.0));
                ids
            };
            self.end_pass();
        }
        copies
    }
}
