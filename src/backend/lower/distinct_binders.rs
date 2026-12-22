use super::sharing::{bound, children};
use super::*;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

struct Walk {
    candidates: BTreeSet<SymbolId>,
    below: HashMap<usize, BTreeSet<SymbolId>>,
    done: HashMap<(usize, Vec<SymbolId>), TlaId>,
}

fn child_scopes(kind: &tla::Kind, scope: &BTreeSet<SymbolId>) -> Vec<BTreeSet<SymbolId>> {
    use tla::Kind as K;
    let with = |symbols: &[SymbolId]| {
        let mut inner = scope.clone();
        inner.extend(symbols.iter().copied());
        inner
    };
    match kind {
        K::Quant { binder, .. } | K::SetFilter { binder, .. } | K::Choose { binder, .. } => {
            vec![scope.clone(), with(&[*binder][..])]
        }
        K::Map { binders, .. } | K::SetMapCartesian { binders, .. } => {
            let symbols = binders.iter().map(|(s, _)| *s).collect::<Vec<_>>();
            let mut scopes = vec![scope.clone(); binders.len()];
            scopes.push(with(&symbols[..]));
            scopes
        }
        K::SetMap {
            binders, predicate, ..
        } => {
            let symbols = binders.iter().map(|(s, _)| *s).collect::<Vec<_>>();
            let mut scopes = (0..binders.len())
                .map(|index| with(&symbols[..index]))
                .collect::<Vec<_>>();
            scopes.push(with(&symbols[..]));
            if predicate.is_some() {
                scopes.push(with(&symbols[..]));
            }
            scopes
        }
        K::Let { bindings, .. } => {
            let symbols = bindings.iter().map(|(s, _)| *s).collect::<Vec<_>>();
            (0..=bindings.len())
                .map(|index| with(&symbols[..index]))
                .collect()
        }
        K::Lambda { parameters, .. } => vec![with(&parameters[..])],
        K::LetOperator {
            name, parameters, ..
        } => {
            let mut inner = parameters.clone();
            inner.push(*name);
            vec![with(&inner[..]), with(&[*name][..])]
        }
        K::LetFunction { name, binder, .. } => {
            vec![
                with(&[*name][..]),
                with(&[*name, *binder][..]),
                with(&[*name][..]),
            ]
        }
        _ => {
            let mut ids = vec![];
            children(&mut kind.clone(), |child| ids.push(*child));
            vec![scope.clone(); ids.len()]
        }
    }
}

impl Lowering<'_> {
    pub(super) fn distinct_binders(&mut self) {
        let mut places = BTreeMap::<SymbolId, usize>::new();
        let mut seen = HashSet::new();
        let mut pending = vec![];
        for definition in &self.module.definitions {
            for parameter in &definition.parameters {
                *places.entry(*parameter).or_default() += 1;
            }
            pending.push(definition.value);
        }
        while let Some(id) = pending.pop() {
            if !seen.insert(id.0) {
                continue;
            }
            let mut kind = self.module.expressions[id.0].kind.clone();
            for symbol in bound(&kind) {
                *places.entry(symbol).or_default() += 1;
            }
            children(&mut kind, |child| pending.push(*child));
        }
        let mut walk = Walk {
            candidates: places
                .into_iter()
                .filter_map(|(symbol, count)| (count > 1).then_some(symbol))
                .collect(),
            below: HashMap::new(),
            done: HashMap::new(),
        };
        if walk.candidates.is_empty() {
            return;
        }
        for index in 0..self.module.definitions.len() {
            let definition = &self.module.definitions[index];
            let scope = definition.parameters.iter().copied().collect();
            let root = definition.value;
            let value = self.distinct_in(root, &scope, &mut walk);
            self.module.definitions[index].value = value;
        }
    }

    fn bound_below(&self, id: TlaId, walk: &mut Walk) -> BTreeSet<SymbolId> {
        if let Some(found) = walk.below.get(&id.0) {
            return found.clone();
        }
        crate::stack::maybe_grow(|| {
            let mut kind = self.module.expressions[id.0].kind.clone();
            let mut found = bound(&kind)
                .into_iter()
                .filter(|symbol| walk.candidates.contains(symbol))
                .collect::<BTreeSet<_>>();
            let mut ids = vec![];
            children(&mut kind, |child| ids.push(*child));
            for child in ids {
                found.extend(self.bound_below(child, walk));
            }
            walk.below.insert(id.0, found.clone());
            found
        })
    }

    fn distinct_in(&mut self, id: TlaId, scope: &BTreeSet<SymbolId>, walk: &mut Walk) -> TlaId {
        let below = self.bound_below(id, walk);
        if below.is_empty() {
            return id;
        }
        let key = (id.0, below.intersection(scope).copied().collect::<Vec<_>>());
        if let Some(result) = walk.done.get(&key) {
            return *result;
        }
        let result = crate::stack::maybe_grow(|| {
            let clashes = bound(&self.module.expressions[id.0].kind)
                .into_iter()
                .filter(|symbol| scope.contains(symbol))
                .collect::<Vec<_>>();
            let current = if clashes.is_empty() {
                id
            } else {
                self.renamed_binders(id, &clashes, walk)
            };
            self.distinct_children(current, scope, walk)
        });
        walk.done.insert(key, result);
        result
    }

    fn renamed_binders(&mut self, id: TlaId, clashes: &[SymbolId], walk: &mut Walk) -> TlaId {
        let names = clashes
            .iter()
            .map(|symbol| (*symbol, self.runtime_fresh_copy(*symbol)))
            .collect::<BTreeMap<_, _>>();
        let renamed = self.runtime_renamed(id, &names, &BTreeMap::new(), &mut HashMap::new());
        walk.candidates.extend(names.values().copied());
        renamed
    }

    fn distinct_children(
        &mut self,
        id: TlaId,
        scope: &BTreeSet<SymbolId>,
        walk: &mut Walk,
    ) -> TlaId {
        let node = self.module.expressions[id.0].clone();
        let mut kind = node.kind;
        let scopes = child_scopes(&kind, scope);
        let mut ids = vec![];
        children(&mut kind, |child| ids.push(*child));
        let news = ids
            .iter()
            .zip(&scopes)
            .map(|(child, scope)| self.distinct_in(*child, scope, walk))
            .collect::<Vec<_>>();
        if news == ids {
            return id;
        }
        let moved = ids
            .iter()
            .zip(&news)
            .map(|(old, new)| (old.0, *new))
            .collect::<HashMap<_, _>>();
        let mut news = news.into_iter();
        children(&mut kind, |child| *child = news.next().unwrap());
        let result = self.module.push(kind, &node.origin);
        if let Some((condition, body)) = self.runtime_guards.get(&id.0).copied() {
            let at = |child: TlaId| moved.get(&child.0).copied().unwrap_or(child);
            self.runtime_guards
                .insert(result.0, (at(condition), at(body)));
        }
        result
    }
}
