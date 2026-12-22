use super::core::{
    ActionId, ActionKind, Binary, Builtin, DefinitionKind, ExprId, ExprKind, Literal, Model,
    Refinement, SymbolId, SymbolKind, Unary, ValueType, Write,
};
use crate::ast::Span;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub(crate) struct Bounds {
    #[cfg(any(feature = "native", target_arch = "wasm32"))]
    pub states: BTreeMap<SymbolId, usize>,
    #[cfg(any(feature = "native", test))]
    pub capacity: usize,
    pub expressions: BTreeMap<ExprId, usize>,
}

#[derive(Clone, Debug)]
pub(crate) struct BoundError {
    pub span: Span,
    pub name: String,
    pub reason: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Env {
    lists: BTreeMap<SymbolId, usize>,
    nested: BTreeMap<SymbolId, usize>,
    integers: BTreeMap<SymbolId, (i128, i128)>,
}

pub(crate) fn analyze(model: &Model, steps: Option<usize>) -> Result<Bounds, BoundError> {
    Analyzer::new(model).analyze(steps)
}

#[cfg(feature = "native")]
pub(crate) fn integer_interval(
    model: &Model,
    id: ExprId,
    states: &BTreeMap<SymbolId, usize>,
) -> Option<(i128, i128)> {
    let mut analyzer = Analyzer::new(model);
    let env = Env::default();
    Some((
        analyzer.integer_lower(id, &env, states)?,
        analyzer.integer_upper(id, &env, states)?,
    ))
}

#[cfg(any(feature = "native", target_arch = "wasm32"))]
pub(crate) fn finite_capacities(model: &Model) -> Option<BTreeMap<SymbolId, usize>> {
    if let Ok(bounds) = Analyzer::new(model).analyze_mode(Some(64), true) {
        return Some(bounds.states);
    }
    let mut finite = BTreeMap::new();
    for state in &model.states {
        if !type_contains_list(
            model,
            model.symbol(*state).ty.as_ref()?,
            &mut BTreeSet::new(),
        ) {
            continue;
        }
        let mut isolated = model.clone();
        isolated.states = vec![*state];
        for action in &mut isolated.actions {
            if let ActionKind::Updates(updates) = &mut action.kind {
                updates.writes.retain(|write| match write {
                    Write::Keep(target)
                    | Write::Set { state: target, .. }
                    | Write::Uniform { state: target, .. }
                    | Write::Entries { state: target, .. } => target == state,
                });
            }
        }
        if let Ok(bounds) = Analyzer::new(&isolated).analyze_mode(Some(64), true) {
            finite.extend(bounds.states);
        }
    }
    Some(finite)
}

struct Analyzer<'a> {
    model: &'a Model,
    definitions: Vec<Option<&'a DefinitionKind>>,
    expressions: BTreeMap<ExprId, usize>,
    call_stack: BTreeSet<SymbolId>,
    visited: BTreeSet<AnalysisKey>,
    list_cache: BTreeMap<AnalysisKey, usize>,
    nested_cache: BTreeMap<AnalysisKey, usize>,
    integer_cache: BTreeMap<AnalysisKey, (Option<i128>, Option<i128>)>,
    set_cache: BTreeMap<AnalysisKey, Result<usize, String>>,
    init_writes: BTreeMap<ActionId, InitWrites>,
    #[cfg(test)]
    legacy_init_scan: bool,
    free_cache: std::cell::RefCell<BTreeMap<(ExprId, Vec<SymbolId>), bool>>,
}

#[cfg(test)]
mod tests;

mod intervals;
pub(crate) use intervals::interval_power;
pub(crate) use intervals::interval_products;
pub(crate) use intervals::interval_quotients;
use intervals::literal_int;
use intervals::refinement_high;
use intervals::refinement_low;
mod types;
pub(crate) use types::finite_type_size;
pub(crate) use types::type_contains_list;
mod analysis;
mod integers;
mod lists;
mod nested;
mod sets;
mod visit;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct AnalysisKey(ExprId, Env, BTreeMap<SymbolId, usize>, BTreeSet<SymbolId>);
impl Analyzer<'_> {
    fn analysis_key(
        &self,
        id: ExprId,
        env: &Env,
        states: &BTreeMap<SymbolId, usize>,
    ) -> AnalysisKey {
        AnalysisKey(id, env.clone(), states.clone(), self.call_stack.clone())
    }
}

#[cfg(test)]
mod cost_tests;

#[cfg(test)]
mod diamond_tests;

#[derive(Default)]
struct InitWrites {
    states: BTreeMap<SymbolId, Vec<usize>>,
    uniform: Vec<usize>,
}
