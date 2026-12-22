use super::*;
use crate::backend::rewrites::Before;

impl Lowering<'_> {
    pub(super) fn share_above_binders(
        &mut self,
        candidates: &BTreeMap<usize, ValueType>,
        definitions: &[usize],
    ) {
        let count = self.module.expressions.len();
        let mut edges: Vec<Vec<usize>> = Vec::with_capacity(count);
        for index in 0..count {
            let mut kind = self.module.expressions[index].kind.clone();
            let mut ids = vec![];
            children(&mut kind, |id| ids.push(id.0));
            edges.push(ids);
        }
        let mut free: Vec<BTreeSet<SymbolId>> = vec![BTreeSet::new(); count];
        let mut order = vec![];
        let mut visited = BTreeSet::new();
        for index in 0..count {
            post_order(index, &edges, &mut visited, &mut order);
        }
        for index in order {
            let kind = &self.module.expressions[index].kind;
            let mut names = BTreeSet::new();
            if let tla::Kind::Name(s) | tla::Kind::Prime(s) = kind {
                names.insert(*s);
            }
            for child in &edges[index] {
                names.extend(free[*child].iter().copied());
            }
            for binder in bound(kind) {
                names.remove(&binder);
            }
            free[index] = names;
        }
        let mut sizes = BTreeMap::new();
        let mut known = candidates.clone();
        let mut seen = BTreeSet::new();
        let mut pending = definitions
            .iter()
            .map(|definition| (self.module.definitions[*definition].value.0, false))
            .collect::<Vec<_>>();
        while let Some((id, under)) = pending.pop() {
            if !seen.insert((id, under)) {
                continue;
            }
            let under = under || passes::prime_form(&self.module.expressions[id].kind);
            let binders = bound(&self.module.expressions[id].kind);
            let is_binder = matches!(
                self.module.expressions[id].kind,
                tla::Kind::Quant { .. }
                    | tla::Kind::Choose { .. }
                    | tla::Kind::SetFilter { .. }
                    | tla::Kind::Map { .. }
                    | tla::Kind::SetMap { .. }
                    | tla::Kind::SetMapCartesian { .. }
            );
            let mut next = id;
            if is_binder && !under {
                next =
                    self.share_above_one(id, &binders, &known, &mut edges, &mut free, &mut sizes);
                if next != id {
                    known.extend(self.copied_values.drain(..));
                }
            }
            for child in edges[next].clone() {
                pending.push((child, under));
            }
        }
    }

    fn share_above_one(
        &mut self,
        id: usize,
        binders: &[SymbolId],
        known: &BTreeMap<usize, ValueType>,
        edges: &mut Vec<Vec<usize>>,
        free: &mut Vec<BTreeSet<SymbolId>>,
        sizes: &mut BTreeMap<usize, usize>,
    ) -> usize {
        let mut kind = self.module.expressions[id].kind.clone();
        let mut roots = vec![];
        let per_element = per_element_children(&kind);
        children(&mut kind, |child| {
            if per_element.contains(&child.0) {
                roots.push(child.0);
            }
        });
        let mut locals = binders.iter().copied().collect::<BTreeSet<_>>();
        let mut body = vec![];
        let mut visited = BTreeSet::new();
        for root in &roots {
            post_order(*root, edges, &mut visited, &mut body);
        }
        for node in &body {
            locals.extend(bound(&self.module.expressions[*node].kind));
        }
        let mut selected = BTreeSet::new();
        let mut pending = roots.clone();
        let mut walked = BTreeSet::new();
        while let Some(node) = pending.pop() {
            if !walked.insert(node) {
                continue;
            }
            if known.contains_key(&node)
                && !edges[node].is_empty()
                && free[node].is_disjoint(&locals)
                && !free[node].is_empty()
                && self.node_count(node, edges, sizes) >= SMALLEST_SHARED
                && !self.reads_a_prime(node, edges)
            {
                selected.insert(node);
                continue;
            }
            pending.extend(edges[node].iter().copied());
        }
        if selected.is_empty() {
            return id;
        }
        self.begin_pass("above-binders");
        let mut rewritten = BTreeMap::new();
        let mut bindings = vec![];
        let mut copies = vec![];
        for node in body {
            let original = self.module.expressions[node].clone();
            let mut kind = original.kind.clone();
            let mut changed = false;
            children(&mut kind, |child| {
                let next = rewritten[&child.0];
                changed |= next != child.0;
                *child = TlaId(next);
            });
            let at = if !changed {
                node
            } else {
                graph_row(&kind, edges, free);
                let at = self.module.push(kind, &original.origin).0;
                if let Some(ty) = known.get(&node) {
                    copies.push((at, ty.clone()));
                }
                at
            };
            let replacement = if selected.contains(&node) {
                let symbol = self.fresh(known[&node].clone());
                bindings.push((symbol, TlaId(at)));
                let name = tla::Kind::Name(symbol);
                graph_row(&name, edges, free);
                let name = self.module.push(name, &original.origin);
                self.note_rewrite("above-binder", Before::Output(at), name, Vec::new);
                name.0
            } else {
                at
            };
            rewritten.insert(node, replacement);
        }
        self.copied_values = copies;
        self.module.text_moved = true;
        let origin = self.module.expressions[id].origin.clone();
        let mut kind = self.module.expressions[id].kind.clone();
        children(&mut kind, |child| {
            if let Some(next) = rewritten.get(&child.0)
                && per_element.contains(&child.0)
            {
                *child = TlaId(*next);
            }
        });
        graph_row(&kind, edges, free);
        let inner = self.module.push(kind, &origin);
        let wrapped = tla::Kind::Let {
            bindings,
            value: inner,
        };
        self.module.expressions[id].kind = wrapped;
        self.note_rewrite("above-binder", Before::Output(inner.0), TlaId(id), Vec::new);
        let mut kind = self.module.expressions[id].kind.clone();
        let mut ids = vec![];
        children(&mut kind, |child| ids.push(child.0));
        edges[id] = ids;
        let mut names = BTreeSet::new();
        for child in &edges[id] {
            names.extend(free[*child].iter().copied());
        }
        for binder in bound(&self.module.expressions[id].kind) {
            names.remove(&binder);
        }
        free[id] = names;
        self.end_pass();
        inner.0
    }

    fn node_count(
        &self,
        node: usize,
        edges: &[Vec<usize>],
        sizes: &mut BTreeMap<usize, usize>,
    ) -> usize {
        if let Some(found) = sizes.get(&node) {
            return *found;
        }
        let total = edges[node]
            .iter()
            .map(|child| self.node_count(*child, edges, sizes))
            .fold(1usize, usize::saturating_add);
        sizes.insert(node, total);
        total
    }

    fn reads_a_prime(&self, node: usize, edges: &[Vec<usize>]) -> bool {
        let mut seen = BTreeSet::new();
        let mut pending = vec![node];
        while let Some(at) = pending.pop() {
            if !seen.insert(at) {
                continue;
            }
            let kind = &self.module.expressions[at].kind;
            if passes::prime_form(kind) || matches!(kind, tla::Kind::Prime(_)) {
                return true;
            }
            pending.extend(edges[at].iter().copied());
        }
        false
    }
}

const SMALLEST_SHARED: usize = 3;

fn per_element_children(kind: &tla::Kind) -> Vec<usize> {
    use tla::Kind as K;
    match kind {
        K::Quant { value, .. }
        | K::Choose {
            predicate: value, ..
        }
        | K::SetFilter {
            predicate: value, ..
        }
        | K::Map { value, .. }
        | K::SetMapCartesian { value, .. } => vec![value.0],
        K::SetMap {
            value, predicate, ..
        } => std::iter::once(value.0)
            .chain(predicate.iter().map(|predicate| predicate.0))
            .collect(),
        _ => vec![],
    }
}
