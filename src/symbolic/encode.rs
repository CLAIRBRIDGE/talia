use std::sync::Arc;
mod assumptions;
mod closed_ranges;
mod initialize;
pub(crate) use initialize::Preparation;
mod prelude;
mod prelude_record;
mod queries;
mod record_reach;
use record_reach::recursive_field_equal;
mod refine_members;
mod refinements;
mod state_constraints;
mod states;
mod validate;
pub(crate) use validate::validate_model_types;
mod warnings;
use warnings::first_model_warning;
mod actions;
mod binders;
mod boolean;
mod call_contracts;
mod comprehensions;
mod constant_bindings;
mod constant_eval;
mod domain_modes;
mod domains;
mod expressions;
mod finite;
mod folds;
mod jobs;
mod map_sum;
mod ordered;
mod pending;
mod permutations;
mod sharing;
mod sharing_context;
type Environment = sharing_context::Slots<Option<Term>>;
mod traces;
mod writes;
#[cfg(test)]
use jobs::encode_preview;
pub(super) use jobs::is_inconclusive;
pub(crate) use jobs::{check_inductive_job, check_job};
use jobs::{inconclusive, tool_error};
mod smt_types;
use smt_types::{
    action_name, datatype_dependencies, datatype_dependencies_for, datatype_types, enum_sort,
    enum_value, list_constructor, list_length_selector, list_sort, list_values_selector,
    map_constructor, map_domain_selector, map_size_selector, map_sort, map_values_selector,
    parameter_name, record_constructor, record_selector, record_sort, smt_value_type, sort,
    state_name, stopped_name, tuple_constructor, tuple_selector, tuple_sort, type_key,
};
mod smt_terms;
use smt_terms::{
    and, integer, is_atom, let_chain, located, model_error, or, outside_tlc_range, smt_power,
};
mod equality;
mod equality_estimate;
use equality::{ordered_equal, ordered_less};
mod collections;
use collections::{
    bounded_array, bounded_sequence_items, collection_name, conditional_store, list_term_from_text,
    product, set_term, symbolic_update_map,
};
mod constant_order;
mod constants;
mod map_keys;
mod pick_order;
use constants::{
    canonical_constant_map, canonical_constant_set, constant_term, constant_type,
    constant_with_type,
};
mod decode;
use decode::{Evaluate, decode_trace_value};
mod distinct;
mod probe;
pub(crate) use probe::evaluate_constant;
mod decimal;
use decimal::{
    decimal, decimal_to_smt, negate_decimal, outside_tlc_decimal, parse_integer, smt_decimal,
};
mod values;
#[cfg(test)]
use super::DEFAULT_MEMORY_LIMIT_MB;
use super::solver::{Backend, SExpr, Sat, SmtSolver, Solver};
use super::specialize;
use crate::{
    artifact::Job,
    ast::{DeclKind, ExprKind as AstExprKind, Span},
    backend::core::{
        self, ActionId, ActionKind, Binary, Builtin, DefinitionKind, ExprId, ExprKind, Literal,
        Pattern, Phase, SymbolId, SymbolKind, Unary, ValueType, Write,
    },
    check::Checked,
    trace,
};
use std::{
    cmp::Ordering,
    collections::{BTreeMap, BTreeSet, HashMap},
    path::Path,
    time::Duration,
};
use values::{default_value, pattern_condition};

mod temporal;
pub(crate) use temporal::{TemporalResult, check_refinement_fairness_job, check_temporal_job};

const MAX_FINITE_DOMAIN: usize = 32;
#[doc = "A cost limit, not a soundness condition."]
const MAX_EXPANDED_BODY_COPIES: usize = 10_000;
const MAX_FOLD_DOMAIN: usize = 10_001;

pub(crate) struct CheckResult {
    pub actual: trace::Actual,
    pub trace: Option<trace::Trace>,
    pub error: Option<String>,
    pub warnings: Vec<trace::Warning>,
    pub runtime_error: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Term {
    text: String,
    ty: ValueType,
}

#[derive(Clone, Debug)]
struct DomainItem {
    value: Term,
    condition: String,
}

#[derive(Clone)]
struct ErrorSite {
    condition: String,
    span: Span,
    message: String,
}

#[derive(Clone)]
struct IntegerObservation {
    condition: String,
    term: String,
    span: Span,
}

#[derive(Clone)]
struct Leaf {
    symbol: SymbolId,
    arguments: Vec<Term>,
}

#[derive(Clone)]
struct ActionPath {
    condition: String,
    writes: Vec<Term>,
    leaf: Leaf,
    assertion: Option<usize>,
}

#[derive(Clone)]
struct ActionMeta {
    name: String,
    source: Span,
    parameters: Vec<(String, Term)>,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Constant {
    Int(String),
    Bool(bool),
    Enum(SymbolId, String),
    Record(SymbolId, String, Vec<(String, Constant)>),
    Tuple(Vec<Constant>),
    Set(Arc<ValueType>, Vec<Constant>),
    List(Arc<ValueType>, Vec<Constant>),
    Map(Arc<ValueType>, Arc<ValueType>, Vec<(Constant, Constant)>),
}

#[derive(Clone)]
struct Encoder<'a> {
    model: &'a core::Model,
    checked: &'a Checked,
    scenario_name: String,
    definitions: std::sync::Arc<Vec<Option<&'a DefinitionKind>>>,
    state_indices: std::sync::Arc<Vec<Option<usize>>>,
    scenario: std::sync::Arc<Vec<Option<Constant>>>,
    fixed_domains: std::sync::Arc<Vec<Option<Vec<Constant>>>>,
    constructed_frames: BTreeSet<usize>,
    checked_state_depth: Option<usize>,
    finite_nested_keys: bool,
    key_slots: BTreeMap<String, key_slots::KeySlots>,
    domain_sources: sharing_context::Slots<Option<ExprId>>,
    errors: Vec<ErrorSite>,
    observations: Vec<IntegerObservation>,
    warning: Option<trace::Warning>,
    actions: BTreeMap<i64, ActionMeta>,
    next_action: i64,
    next_fresh: usize,
    whole_run: bool,
    old_domains: bool,
    quantifier_domain: bool,
    expand_quantifier_nest: Option<bool>,
    quantifier_body_costs: std::cell::RefCell<HashMap<ExprId, Option<usize>>>,
    scope_work: [u64; 6],
    pending: pending::PendingDeclarations,
    pending_assertions: Vec<String>,
    pending_definitions: Vec<String>,
    written: refine_members::Written,
    equality_budget: equality::EqualityBudget,
    symbolic_binder_depth: usize,
    assertion_actions: BTreeMap<usize, Vec<i64>>,
    recursion_bounds: std::sync::Arc<BTreeMap<SymbolId, usize>>,
    recursion_depths: sharing_context::Slots<Option<usize>>,
    unroll: Option<usize>,
    next_unroll: usize,
    environment_nodes: sharing_context::SharedNodes<Option<Term>>,
    list_bound: usize,
    list_state_bounds: Arc<BTreeMap<SymbolId, usize>>,
    spec_name: Option<String>,
    constant_cache: std::cell::RefCell<BTreeMap<sharing::ConstantKey, sharing::ConstantResult>>,
    expression_scope: Option<sharing::ExpressionScope>,
    enclosing_expression_scopes: Vec<sharing::ExpressionScope>,
    next_shared: usize,
    prelude: Arc<std::sync::OnceLock<Vec<String>>>,
    pick_ranks: Arc<std::sync::OnceLock<crate::explore::PickRanks>>,
    default_cache: std::cell::RefCell<BTreeMap<ValueType, Result<String, String>>>,
    sort_cache: std::cell::RefCell<BTreeMap<ValueType, Result<String, String>>>,
    finite_cache: std::cell::RefCell<
        BTreeMap<(ValueType, core::Refinement), Result<Option<Vec<Term>>, String>>,
    >,
    simple_keys: std::cell::RefCell<boolean::SimpleKeys>,
    record_path: Vec<SymbolId>,
}

#[cfg(test)]
mod tests;

mod expr_binary;
mod expr_control;
mod expr_functions;
mod expr_list_order;
mod expr_list_transforms;
mod expr_lists;
mod expr_maps;
mod expr_numbers;
mod expr_ordered_collections;
mod expr_records;
mod expr_sets;
mod expr_values;
mod key_slots;
mod quantifier_budget;

#[cfg(test)]
mod probe_tests;

#[cfg(test)]
mod tool_z3 {
    use super::*;
    mod sharing_audit_tests;
    mod sharing_tests;
}

#[cfg(test)]
mod cost_tests;

#[cfg(test)]
use constants::constant_pick_order;
