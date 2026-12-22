use super::{bind::BinderPass, graph::*, source::ModuleId};
use crate::tla_input::raw::{RawDefinition, SourceSpan};
use std::collections::BTreeSet;

impl BinderPass<'_> {
    pub(super) fn instance_exports(
        &mut self,
        instance: InstanceId,
        owner: ModuleId,
        scope: ScopeId,
        def: Option<&RawDefinition>,
        formals: &[SymbolId],
        local: bool,
        span: &SourceSpan,
        module: &ModuleRecord,
    ) -> (Vec<SymbolId>, Vec<InstanceCopy>, Vec<SymbolId>) {
        let mut roots: Vec<_> = module
            .exports
            .iter()
            .copied()
            .filter(|id| {
                let kind = self.out.symbol(*id).kind;
                matches!(kind, SymbolKind::Operator | SymbolKind::Statement)
                    || (def.is_some() && kind == SymbolKind::Instance)
            })
            .collect();
        roots.sort_by_key(|id| self.out.symbol(*id).kind == SymbolKind::Statement);
        let private = self.private_dependencies(&roots);
        let mut exports = Vec::new();
        let mut copies = Vec::new();
        for source in roots {
            let old = self.out.symbol(source).clone();
            let copy = if def.is_none() && !local && self.parameter_free(old.original.source) {
                source
            } else {
                let copy = SymbolId(self.out.symbols.len());
                let mut new = old.clone();
                new.id = copy;
                new.name = def.map_or_else(
                    || old.name.clone(),
                    |d| format!("{}!{}", d.name.text, old.name),
                );
                new.owner = owner;
                new.scope = scope;
                new.binding_span = span.clone();
                new.visibility = if local {
                    Visibility::Local
                } else {
                    Visibility::Public
                };
                if def.is_some() {
                    new.formals = formals.iter().chain(&old.formals).copied().collect();
                    new.arity = old.arity + formals.len();
                }
                self.out.symbols.push(new);
                copy
            };
            self.insert(scope, copy, false);
            if let Some(kept) = self.out.lookup(scope, &self.out.symbol(copy).name) {
                exports.push(kept);
            }
            copies.push(InstanceCopy {
                instance,
                source,
                copy,
                private: false,
            });
        }
        for source in &private {
            let copy = SymbolId(self.out.symbols.len());
            let mut new = self.out.symbol(*source).clone();
            new.id = copy;
            new.owner = owner;
            new.scope = scope;
            new.binding_span = span.clone();
            new.visibility = Visibility::Local;
            self.out.symbols.push(new);
            copies.push(InstanceCopy {
                instance,
                source: *source,
                copy,
                private: true,
            });
        }
        self.out
            .instance_copies
            .extend(copies.iter().filter(|c| c.source != c.copy).cloned());
        (exports, copies, private)
    }

    pub(super) fn private_dependencies(&self, roots: &[SymbolId]) -> Vec<SymbolId> {
        let mut pending = roots.to_vec();
        let mut seen = BTreeSet::new();
        let mut private = Vec::new();
        while let Some(symbol) = pending.pop() {
            if !seen.insert(symbol) {
                continue;
            }
            if !roots.contains(&symbol)
                && !matches!(
                    self.out.symbol(symbol).kind,
                    SymbolKind::Formal
                        | SymbolKind::Bound
                        | SymbolKind::Constant
                        | SymbolKind::Variable
                )
            {
                private.push(symbol);
            }
            for copy in self.out.instance_copies.iter().filter(|c| c.copy == symbol) {
                if copy.source != symbol {
                    pending.push(copy.source);
                }
                if let Some(i) = self
                    .out
                    .checked_instances
                    .iter()
                    .find(|i| i.id == copy.instance)
                {
                    for a in &i.actuals {
                        match a.value {
                            ActualValue::Operator(ResolvedCallee::Source(s)) => pending.push(s),
                            ActualValue::Expression(e) | ActualValue::Lambda(e) => {
                                self.expression_dependencies(e, &mut pending);
                            }
                            _ => {}
                        }
                    }
                }
            }
            if let Some(body) = self.out.symbol(symbol).body {
                self.expression_dependencies(body, &mut pending);
            }
        }
        private.sort();
        private
    }
    pub(super) fn expression_dependencies(&self, root: ExprId, symbols: &mut Vec<SymbolId>) {
        let mut pending = vec![root];
        let mut seen = BTreeSet::new();
        while let Some(id) = pending.pop() {
            if !seen.insert(id) {
                continue;
            }
            let e = &self.out.expressions[id.0];
            match e.occurrence {
                Some(OccurrenceBinding::Bound(ResolvedCallee::Source(s))) => symbols.push(s),
                Some(OccurrenceBinding::SelectorView { base, selected }) => {
                    symbols.push(base);
                    pending.push(selected);
                }
                Some(OccurrenceBinding::RetainedSelector { base: Some(s) }) => symbols.push(s),
                _ => {}
            }
            pending.extend(&e.children);
        }
    }
}
