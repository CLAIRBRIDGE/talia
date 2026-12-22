use super::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};

impl Lowering<'_> {
    pub(super) fn runtime_instantiate(
        &mut self,
        value: TlaId,
        parameters: &[SymbolId],
        arguments: &[TlaId],
        scope: &BTreeSet<SymbolId>,
    ) -> TlaId {
        if crate::backend::text_stop::stopped() {
            return value;
        }
        let mut bound = BTreeSet::new();
        self.runtime_bound_in(value, &mut bound, &mut BTreeSet::new());
        let mut named = scope.clone();
        named.extend(parameters.iter().copied());
        let mut seen = BTreeSet::new();
        for argument in arguments {
            self.runtime_symbols_in(*argument, &mut named, &mut seen);
        }
        let names = bound
            .intersection(&named)
            .copied()
            .collect::<Vec<_>>()
            .into_iter()
            .map(|symbol| (symbol, self.runtime_fresh_copy(symbol)))
            .collect::<BTreeMap<_, _>>();
        let value = if names.is_empty() {
            value
        } else {
            self.runtime_renamed(value, &names, &BTreeMap::new(), &mut HashMap::new())
        };
        if parameters.is_empty() {
            return value;
        }
        let substitutions = parameters
            .iter()
            .copied()
            .zip(arguments.iter().copied())
            .collect::<BTreeMap<_, _>>();
        self.substitute_tla(value, &substitutions, &mut HashMap::new())
    }

    fn runtime_bound_in(
        &self,
        id: TlaId,
        bound: &mut BTreeSet<SymbolId>,
        seen: &mut BTreeSet<usize>,
    ) {
        if !seen.insert(id.0) || crate::backend::text_stop::stopped() {
            return;
        }
        let mut kind = self.module.expressions[id.0].kind.clone();
        bound.extend(super::sharing::bound(&kind));
        super::sharing::children(&mut kind, |child| {
            self.runtime_bound_in(*child, bound, seen)
        });
    }

    pub(super) fn runtime_fresh_copy(&mut self, symbol: SymbolId) -> SymbolId {
        let old = self.module.symbols[symbol.0].clone();
        let index = self.module.symbols.len();
        let base = match old.generated_name.rsplit_once('_') {
            Some((base, number)) if number.chars().all(|c| c.is_ascii_digit()) => base,
            _ => old.generated_name.as_str(),
        };
        let name = format!("{base}_{index}");
        self.module.symbols.push(tla::Symbol {
            source_name: name.clone(),
            generated_name: name,
            ..old
        });
        SymbolId(index)
    }

    pub(super) fn runtime_renamed(
        &mut self,
        id: TlaId,
        names: &BTreeMap<SymbolId, SymbolId>,
        active: &BTreeMap<SymbolId, SymbolId>,
        memo: &mut HashMap<usize, TlaId>,
    ) -> TlaId {
        if let Some(result) = memo.get(&id.0) {
            return *result;
        }
        if crate::backend::text_stop::stopped() {
            return id;
        }
        let node = self.module.expressions[id.0].clone();
        let mut kind = node.kind.clone();
        let inner = |binders: &mut [&mut SymbolId]| {
            let mut inner = active.clone();
            for binder in binders.iter_mut() {
                if let Some(name) = names.get(*binder) {
                    inner.insert(**binder, *name);
                    **binder = *name;
                }
            }
            inner
        };
        match &mut kind {
            tla::Kind::Name(symbol) => {
                if let Some(name) = active.get(symbol) {
                    *symbol = *name;
                }
            }
            tla::Kind::Quant {
                binder,
                domain,
                value: body,
                ..
            }
            | tla::Kind::SetFilter {
                binder,
                domain,
                predicate: body,
            }
            | tla::Kind::Choose {
                binder,
                domain,
                predicate: body,
            } => {
                let scope = inner(&mut [binder]);
                *domain = self.runtime_renamed(*domain, names, active, memo);
                *body = self.runtime_renamed_in(*body, names, &scope, active, memo);
            }
            tla::Kind::Map { binders, value } | tla::Kind::SetMapCartesian { binders, value } => {
                for (_, domain) in binders.iter_mut() {
                    *domain = self.runtime_renamed(*domain, names, active, memo);
                }
                let scope = inner(&mut binders.iter_mut().map(|(b, _)| b).collect::<Vec<_>>());
                *value = self.runtime_renamed_in(*value, names, &scope, active, memo);
            }
            tla::Kind::SetMap {
                binders,
                value,
                predicate,
            } => {
                let mut scope = active.clone();
                for (binder, domain) in binders.iter_mut() {
                    *domain = self.runtime_renamed_in(*domain, names, &scope, active, memo);
                    if let Some(name) = names.get(binder) {
                        scope.insert(*binder, *name);
                        *binder = *name;
                    }
                }
                *value = self.runtime_renamed_in(*value, names, &scope, active, memo);
                if let Some(predicate) = predicate {
                    *predicate = self.runtime_renamed_in(*predicate, names, &scope, active, memo);
                }
            }
            tla::Kind::Let { bindings, value } => {
                let mut scope = active.clone();
                for (binder, binding) in bindings.iter_mut() {
                    *binding = self.runtime_renamed_in(*binding, names, &scope, active, memo);
                    if let Some(name) = names.get(binder) {
                        scope.insert(*binder, *name);
                        *binder = *name;
                    }
                }
                *value = self.runtime_renamed_in(*value, names, &scope, active, memo);
            }
            tla::Kind::Lambda { parameters, body } => {
                let scope = inner(&mut parameters.iter_mut().collect::<Vec<_>>());
                *body = self.runtime_renamed_in(*body, names, &scope, active, memo);
            }
            tla::Kind::LetOperator {
                name,
                parameters,
                body,
                value,
            } => {
                let outer = inner(&mut [name]);
                let mut scope = outer.clone();
                for parameter in parameters.iter_mut() {
                    if let Some(new) = names.get(parameter) {
                        scope.insert(*parameter, *new);
                        *parameter = *new;
                    }
                }
                *body = self.runtime_renamed_in(*body, names, &scope, active, memo);
                *value = self.runtime_renamed_in(*value, names, &outer, active, memo);
            }
            tla::Kind::LetFunction {
                name,
                binder,
                domain,
                body,
                value,
            } => {
                let outer = inner(&mut [name]);
                let mut scope = outer.clone();
                if let Some(new) = names.get(binder) {
                    scope.insert(*binder, *new);
                    *binder = *new;
                }
                *domain = self.runtime_renamed_in(*domain, names, &outer, active, memo);
                *body = self.runtime_renamed_in(*body, names, &scope, active, memo);
                *value = self.runtime_renamed_in(*value, names, &outer, active, memo);
            }
            _ => {}
        }
        if !matches!(
            node.kind,
            tla::Kind::Name(_)
                | tla::Kind::Quant { .. }
                | tla::Kind::SetFilter { .. }
                | tla::Kind::Choose { .. }
                | tla::Kind::Map { .. }
                | tla::Kind::SetMapCartesian { .. }
                | tla::Kind::SetMap { .. }
                | tla::Kind::Let { .. }
                | tla::Kind::Lambda { .. }
                | tla::Kind::LetOperator { .. }
                | tla::Kind::LetFunction { .. }
        ) {
            super::sharing::children(&mut kind, |child| {
                *child = self.runtime_renamed(*child, names, active, memo);
            });
        }
        let result = if kind == node.kind {
            id
        } else {
            self.module.push(kind, &node.origin)
        };
        memo.insert(id.0, result);
        if result != id
            && let Some((condition, body)) = self.runtime_guards.get(&id.0).copied()
        {
            let condition = self.runtime_renamed(condition, names, active, memo);
            let body = self.runtime_renamed(body, names, active, memo);
            self.runtime_guards.insert(result.0, (condition, body));
        }
        result
    }

    fn runtime_renamed_in(
        &mut self,
        id: TlaId,
        names: &BTreeMap<SymbolId, SymbolId>,
        scope: &BTreeMap<SymbolId, SymbolId>,
        active: &BTreeMap<SymbolId, SymbolId>,
        memo: &mut HashMap<usize, TlaId>,
    ) -> TlaId {
        if scope == active {
            self.runtime_renamed(id, names, active, memo)
        } else {
            self.runtime_renamed(id, names, scope, &mut HashMap::new())
        }
    }
}
