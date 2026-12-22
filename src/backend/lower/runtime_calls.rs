use super::*;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct RuntimeWalk {
    pub(super) templates: BTreeMap<SymbolId, Vec<FoundRuntimeCheck>>,
    pub(super) local_operators: BTreeMap<SymbolId, Vec<SymbolId>>,
    pub(super) scope: BTreeSet<SymbolId>,
}

impl Lowering<'_> {
    pub(super) fn runtime_applied(
        &mut self,
        function: TlaId,
        arguments: &[TlaId],
        visiting: &mut BTreeSet<SymbolId>,
        walk: &mut RuntimeWalk,
    ) -> Option<Vec<FoundRuntimeCheck>> {
        if crate::backend::text_stop::stopped() {
            return Some(Vec::new());
        }
        let truth = self.truth();
        match self.module.expressions[function.0].kind.clone() {
            tla::Kind::Lambda { parameters, body } if parameters.len() == arguments.len() => {
                let scope = walk.scope.clone();
                let body = self.runtime_instantiate(body, &parameters, arguments, &scope);
                Some(self.runtime_checks_in_cached(body, truth, visiting, walk))
            }
            tla::Kind::Name(symbol) => {
                if let Some(parameters) = walk.local_operators.get(&symbol).cloned() {
                    if parameters.len() != arguments.len() {
                        return None;
                    }
                    let templates = walk.templates.get(&symbol).cloned().unwrap_or_default();
                    return Some(self.runtime_instances(
                        templates,
                        &parameters,
                        arguments,
                        walk,
                        false,
                    ));
                }
                let definition = self
                    .module
                    .definitions
                    .iter()
                    .find(|definition| definition.name == symbol)
                    .cloned()?;
                if definition.parameters.len() != arguments.len() {
                    return None;
                }
                let operator_argument = definition.parameters.iter().any(|parameter| {
                    matches!(
                        self.module.symbols[parameter.0].ty,
                        Some(ValueType::Function(..))
                    )
                }) || arguments
                    .iter()
                    .any(|argument| self.runtime_operator(*argument, walk));
                if operator_argument {
                    if !visiting.insert(symbol) {
                        return Some(Vec::new());
                    }
                    let scope = walk.scope.clone();
                    let body = self.runtime_instantiate(
                        definition.value,
                        &definition.parameters,
                        arguments,
                        &scope,
                    );
                    let found = self.runtime_checks_in_cached(body, truth, visiting, walk);
                    visiting.remove(&symbol);
                    return Some(found);
                }
                let unrolled = self
                    .recursive_versions
                    .values()
                    .any(|versions| versions.contains(&symbol));
                let templates = if let Some(templates) = walk.templates.get(&symbol) {
                    templates.clone()
                } else if let Some(templates) = self.runtime.unrolled_templates.get(&symbol) {
                    templates.clone()
                } else if visiting.insert(symbol) {
                    let scope = std::mem::take(&mut walk.scope);
                    let mut templates =
                        self.runtime_checks_in_cached(definition.value, truth, visiting, walk);
                    walk.scope = scope;
                    visiting.remove(&symbol);
                    if unrolled {
                        templates = self.runtime_merged(templates);
                        let saved = templates.clone();
                        self.runtime.unrolled_templates.insert(symbol, saved);
                    }
                    walk.templates.insert(symbol, templates.clone());
                    templates
                } else {
                    Vec::new()
                };
                Some(self.runtime_instances(
                    templates,
                    &definition.parameters,
                    arguments,
                    walk,
                    unrolled,
                ))
            }
            _ => None,
        }
    }

    fn runtime_operator(&self, id: TlaId, walk: &RuntimeWalk) -> bool {
        match &self.module.expressions[id.0].kind {
            tla::Kind::Lambda { .. } => true,
            tla::Kind::Name(symbol) => {
                walk.local_operators
                    .get(symbol)
                    .is_some_and(|parameters| !parameters.is_empty())
                    || self.module.definitions.iter().any(|definition| {
                        definition.name == *symbol && !definition.parameters.is_empty()
                    })
            }
            _ => false,
        }
    }

    pub(super) fn runtime_named(
        &mut self,
        id: TlaId,
        symbol: SymbolId,
        visiting: &mut BTreeSet<SymbolId>,
        walk: &mut RuntimeWalk,
    ) -> Vec<FoundRuntimeCheck> {
        let value = walk.local_operators.get(&symbol).is_some_and(Vec::is_empty)
            || (symbol.0 < self.source.symbols.len()
                && matches!(
                    self.source.symbol(symbol).kind,
                    source::SymbolKind::Derived | source::SymbolKind::Constant
                ));
        if !value {
            return Vec::new();
        }
        self.runtime_applied(id, &[], visiting, walk)
            .unwrap_or_default()
    }

    pub(super) fn runtime_selected(
        &mut self,
        sequence: TlaId,
        test: TlaId,
        visiting: &mut BTreeSet<SymbolId>,
        walk: &mut RuntimeWalk,
    ) -> Vec<FoundRuntimeCheck> {
        let index = self.fresh(ValueType::Int);
        let position = self.name(index);
        let element = self.index(sequence, position);
        let Some(found) = self.runtime_applied(test, &[element], visiting, walk) else {
            return Vec::new();
        };
        let domain = self.domain(sequence);
        found
            .into_iter()
            .map(|mut check| {
                check.bad = self.node(tla::Kind::Quant {
                    universal: false,
                    binder: index,
                    domain,
                    value: check.bad,
                });
                check
            })
            .collect()
    }

    pub(super) fn runtime_same(&self, left: TlaId, right: TlaId) -> bool {
        fn same(
            lowering: &Lowering<'_>,
            left: TlaId,
            right: TlaId,
            memo: &mut std::collections::HashMap<(usize, usize), bool>,
        ) -> bool {
            if left == right {
                return true;
            }
            if crate::backend::text_stop::stopped() {
                return false;
            }
            if let Some(result) = memo.get(&(left.0, right.0)) {
                return *result;
            }
            let shape = |id: TlaId| {
                let mut kind = lowering.module.expressions[id.0].kind.clone();
                let mut children = Vec::new();
                super::sharing::children(&mut kind, |child| {
                    children.push(*child);
                    *child = TlaId(0);
                });
                (kind, children)
            };
            let ((left_kind, left_children), (right_kind, right_children)) =
                (shape(left), shape(right));
            let result = left_kind == right_kind
                && left_children.len() == right_children.len()
                && left_children
                    .iter()
                    .zip(&right_children)
                    .all(|(left, right)| same(lowering, *left, *right, memo));
            memo.insert((left.0, right.0), result);
            result
        }
        same(self, left, right, &mut std::collections::HashMap::new())
    }

    pub(super) fn runtime_reads_symbol(&self, check: TlaId, name: SymbolId) -> bool {
        let mut symbols = BTreeSet::new();
        self.runtime_symbols_in(check, &mut symbols, &mut BTreeSet::new());
        symbols.contains(&name)
    }
}
