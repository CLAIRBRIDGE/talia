use super::{bind::BinderPass, graph::*, source::ModuleId};
use crate::tla_input::raw::*;

#[derive(Default)]
pub(super) struct RecursiveIndex {
    by_scope: std::collections::BTreeMap<ScopeId, Vec<SymbolId>>,
    seen: usize,
    next_order: usize,
}

impl BinderPass<'_> {
    fn sync_recursive(&mut self) {
        let index = &mut self.recursive_index;
        while index.seen < self.out.symbols.len() {
            let s = &self.out.symbols[index.seen];
            if s.recursive {
                index.by_scope.entry(s.scope).or_default().push(s.id);
            }
            index.seen += 1;
        }
    }
    fn open_recursive(&mut self, scope: ScopeId) -> Vec<SymbolId> {
        self.sync_recursive();
        let ids = self
            .recursive_index
            .by_scope
            .get(&scope)
            .map_or(&[][..], |v| &v[..]);
        super::cost::visit(1 + ids.len());
        ids.iter()
            .copied()
            .filter(|id| !self.out.symbol(*id).defined)
            .collect()
    }
    pub(super) fn active_recursive_section(&mut self, scope: ScopeId) -> Option<usize> {
        let mut next = Some(scope);
        while let Some(scope) = next {
            if let Some(section) = self
                .open_recursive(scope)
                .first()
                .and_then(|id| self.out.symbol(*id).recursive_section)
            {
                return Some(section);
            }
            next = self.out.context(scope).parent;
        }
        None
    }
    fn next_section_order(&mut self) -> usize {
        let order = self.recursive_index.next_order;
        self.recursive_index.next_order = order + 1;
        order
    }
    pub(super) fn definition_section(&mut self, id: SymbolId, scope: ScopeId) {
        if self.out.symbol(id).recursive_section_order.is_some() {
            return;
        }
        if let Some(section) = self.active_recursive_section(scope) {
            let order = self.next_section_order();
            let recheck = !self.open_recursive(scope).is_empty();
            let symbol = &mut self.out.symbols[id.0];
            symbol.recursive_section = Some(section);
            symbol.recursive_section_order = Some(order);
            symbol.recursive_recheck = recheck;
        }
    }
    pub(super) fn recursive(&mut self, owner: ModuleId, scope: ScopeId, names: &[RawDeclaration]) {
        let section = self
            .active_recursive_section(scope)
            .unwrap_or(self.out.symbols.len());
        for d in names {
            let id = self.symbol(
                owner,
                scope,
                &d.name,
                &d.span,
                SymbolKind::Operator,
                d.arity,
                false,
            );
            self.out.symbols[id.0].recursive = true;
            self.sync_recursive();
            let listed = self.recursive_index.by_scope.entry(scope).or_default();
            if !listed.contains(&id) {
                listed.push(id);
            }
            self.out.symbols[id.0].recursive_section = Some(section);
            self.out.symbols[id.0].recursive_section_order = Some(self.next_section_order());
            self.out.symbols[id.0].recursive_recheck = true;
            self.out.symbols[id.0].recursive_declaration = Some(d.span.clone());
            self.out.symbols[id.0].defined = false;
            self.builtin_conflict(id);
            self.insert(scope, id, false);
        }
    }
    pub(super) fn finish_recursive(&mut self, scope: ScopeId) {
        let unfinished: Vec<_> = self
            .open_recursive(scope)
            .into_iter()
            .map(|id| self.out.symbol(id).clone())
            .collect();
        for s in unfinished {
            self.error(
                ScopeRule::S11,
                format!(
                    "Symbol {} declared in RECURSIVE statement but not defined.",
                    s.name
                ),
                s.recursive_declaration.as_ref().unwrap_or(&s.original.span),
            );
        }
    }
    pub(super) fn placement(&mut self, scope: ScopeId, kind: &str, span: &SourceSpan) {
        let mut cursor = Some(scope);
        while let Some(s) = cursor {
            if !self.open_recursive(s).is_empty() {
                self.error(
                    ScopeRule::S11,
                    format!("{kind} may not appear within a recursive definition section."),
                    span,
                );
                break;
            }
            cursor = self.out.context(s).parent;
        }
    }
}

pub(super) fn placement(kind: &RawUnitKind) -> Option<&'static str> {
    match kind {
        RawUnitKind::Declaration { variable: true, .. } => Some("A VARIABLE declaration"),
        RawUnitKind::Declaration { .. } => Some("A declaration"),
        RawUnitKind::InnerModule(_) => Some("A MODULE "),
        RawUnitKind::OpaqueProof => Some("A proof"),
        RawUnitKind::Theorem(_) => Some("A THEOREM"),
        RawUnitKind::Assumption(_) => Some("An ASSUME"),
        RawUnitKind::UseHide { .. } => Some("A USE or HIDE"),
        _ => None,
    }
}
