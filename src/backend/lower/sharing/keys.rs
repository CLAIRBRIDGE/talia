use super::*;

#[derive(Default)]
pub(super) struct Keys {
    cache: BTreeMap<(usize, Vec<(SymbolId, SymbolId)>), usize>,
    terms: BTreeMap<String, usize>,
}

impl Keys {
    pub(super) fn key(
        &mut self,
        module: &tla::Module,
        id: TlaId,
        scope: &BTreeMap<SymbolId, SymbolId>,
    ) -> usize {
        let context = (id.0, scope.iter().map(|(a, b)| (*a, *b)).collect());
        if let Some(key) = self.cache.get(&context) {
            return *key;
        }
        crate::stack::maybe_grow(|| {
            let mut kind = module.expressions[id.0].kind.clone();
            let mut inner = scope.clone();
            for binder in bound(&kind) {
                let canonical = SymbolId(usize::MAX - inner.len());
                inner.insert(binder, canonical);
            }
            children(&mut kind, |child| {
                *child = TlaId(self.key(module, *child, &inner))
            });
            let rename = |s: &mut SymbolId| {
                if let Some(canonical) = inner.get(s) {
                    *s = *canonical;
                }
            };
            use tla::Kind::*;
            match &mut kind {
                Name(s) | Prime(s) => rename(s),
                Lambda { parameters, .. } => parameters.iter_mut().for_each(rename),
                Map { binders, .. } | SetMap { binders, .. } | SetMapCartesian { binders, .. } => {
                    binders.iter_mut().for_each(|(s, _)| rename(s))
                }
                Quant { binder, .. } | SetFilter { binder, .. } | Choose { binder, .. } => {
                    rename(binder)
                }
                Let { bindings, .. } => bindings.iter_mut().for_each(|(s, _)| rename(s)),
                LetOperator {
                    name, parameters, ..
                } => {
                    rename(name);
                    parameters.iter_mut().for_each(rename);
                }
                LetFunction { name, binder, .. } => {
                    rename(name);
                    rename(binder);
                }
                _ => {}
            }
            let text = format!("{kind:?}");
            let next = self.terms.len();
            let key = *self.terms.entry(text).or_insert(next);
            self.cache.insert(context, key);
            key
        })
    }
}

pub(super) fn coalesce(lowering: &mut Lowering<'_>) {
    let mut keys = Keys::default();
    let mut representatives = BTreeMap::new();
    let mut replacements: Vec<_> = (0..lowering.module.expressions.len()).map(TlaId).collect();
    let shareable = lowering.shareable_values();
    for (target, ty) in &shareable {
        let key = keys.key(&lowering.module, *target, &BTreeMap::new());
        let representative = representatives.entry((ty.clone(), key)).or_insert(*target);
        if target.0 < representative.0 {
            *representative = *target;
        }
    }
    for (target, ty) in &shareable {
        let key = keys.key(&lowering.module, *target, &BTreeMap::new());
        replacements[target.0] = representatives[&(ty.clone(), key)];
    }
    if lowering.module.rewrites.is_some() {
        for (target, _) in &shareable {
            let into = replacements[target.0];
            if into != *target
                && !crate::backend::rewrites::same_tree(
                    &lowering.module.expressions,
                    target.0,
                    into.0,
                )
            {
                let before = crate::backend::rewrites::Before::Input(target.0);
                lowering.note_rewrite("coalesce", before, into, || vec![(into, into)]);
            }
        }
    }
    for node in &mut lowering.module.expressions {
        children(&mut node.kind, |id| *id = replacements[id.0]);
    }
    for definition in &mut lowering.module.definitions {
        definition.value = replacements[definition.value.0];
    }
    for (_, id) in &mut lowering.module.source_expressions {
        *id = replacements[id.0];
    }
    for id in lowering.expressions.iter_mut().flatten() {
        *id = replacements[id.0];
    }
    for (old, new) in &mut lowering.inlined_copies {
        *old = replacements[old.0];
        *new = replacements[new.0];
    }
}
