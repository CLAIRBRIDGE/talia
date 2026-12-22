use super::{core as source, list_bounds, recursion, tla, validate};
use crate::{
    artifact::{diagnostic_text, tla_diagnostic_text, tla_plain_text},
    ast,
    check::Checked,
    plan,
};
use source::{ActionId as CoreActionId, ExprId as CoreExprId, SymbolId, ValueType};
use tla::Id as TlaId;

#[derive(Clone, Copy, Debug)]
pub struct TextId(usize);
#[derive(Clone, Copy, Debug)]
pub struct ArgsId(usize);
#[derive(Clone, Copy, Debug)]
pub struct NodesId(usize);
#[derive(Clone, Copy, Debug)]
pub struct ArmsId(usize);
#[derive(Clone, Copy, Debug)]
pub struct CasesId(usize);
#[derive(Clone, Copy, Debug)]
pub struct BodiesId(usize);
#[derive(Clone, Copy, Debug)]
pub struct EntriesId(usize);
#[derive(Clone, Copy, Debug)]
pub struct TypeId(usize);
#[allow(dead_code, unreachable_patterns, unused_imports)]
#[allow(clippy::all, reason = "ISLE generates this module during the build")]
mod generated {
    include!(concat!(env!("OUT_DIR"), "/backend_rules.rs"));
}
mod constructors;
mod dependent_maps;
mod extrema;
mod facts;
mod fairness;
mod fixed_keys;
mod function_sets;
mod guarded_updates;
mod implied;
mod lazy_values;
mod permutations;
mod set_images;
use generated::Context as _;
use guarded_updates::GuardedUpdates;

struct Lowering<'a> {
    source: &'a source::Model,
    key_proofs: fixed_keys::KeyProofs,
    fold_symbols: std::collections::HashMap<source::Builtin, SymbolId>,
    fold_bodies: std::collections::BTreeSet<(SymbolId, CoreExprId)>,
    module: tla::Module,
    origin: ast::Span,
    expressions: Vec<Option<TlaId>>,
    actions: Vec<Option<TlaId>>,
    runtime_guards: std::collections::BTreeMap<usize, (TlaId, TlaId)>,
    quantified_state_reads: std::collections::BTreeMap<usize, TlaId>,
    guarded_updates: GuardedUpdates,
    texts: Vec<String>,
    arguments: Vec<Vec<CoreExprId>>,
    nodes: Vec<Vec<TlaId>>,
    arms: Vec<Vec<(source::Pattern, CoreExprId)>>,
    cases: Vec<Vec<(Option<TlaId>, TlaId)>>,
    bodies: Vec<Vec<CoreActionId>>,
    entries: Vec<Vec<source::Entry>>,
    types: Vec<ValueType>,
    empty_collections: Vec<(ValueType, SymbolId)>,
    value_order_operators: Vec<(ValueType, SymbolId)>,
    tuple_operators: std::collections::BTreeMap<usize, SymbolId>,
    variant_operators: std::collections::BTreeMap<(SymbolId, String), SymbolId>,
    tla_passes: super::TlaPasses,
    inlined_copies: Vec<(TlaId, TlaId)>,
    copied_values: Vec<(usize, ValueType)>,
    nested: bool,
    powers_of_two_constant: Option<SymbolId>,
    overlap_origin: Option<ast::Span>,
    apalache: bool,
    apalache_inductive: bool,
    strict_tla: bool,
    fold_constant_eventually: bool,
    keep_false_eventually: bool,
    kept_false_eventually: std::collections::BTreeSet<usize>,
    simplify_temporal_negation: bool,
    assert_selector: Option<SymbolId>,
    assert_flags: Vec<SymbolId>,
    mapped_selector: Option<SymbolId>,
    mapped_checks: Vec<(usize, CoreExprId)>,
    stop_flag: Option<SymbolId>,
    symmetric_values: std::collections::BTreeMap<(SymbolId, String), SymbolId>,
    recursive_versions: std::collections::BTreeMap<SymbolId, Vec<SymbolId>>,
    recursive_context: Option<(SymbolId, usize)>,
    recursive_operator_context: Option<(SymbolId, SymbolId, Vec<usize>)>,
    frame: Option<SymbolId>,
    init_runtime_flags: Vec<SymbolId>,
    step_actions: std::collections::BTreeMap<SymbolId, SymbolId>,
    runtime: runtime_sharing::RuntimeShare,
    record_path: Vec<SymbolId>,
}

#[derive(Clone)]
struct FoundRuntimeCheck {
    bad: TlaId,
    message: String,
    source: ast::Span,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum RuntimeUse {
    Init,
    Step,
    Property,
    StepProperty,
}

pub fn lower(source: &source::Model, name: &str, checked: &Checked) -> ast::Result<tla::Module> {
    lower_with_workarounds(source, name, checked, super::CompileOptions::default())
}

pub(crate) fn symmetry_value_names(
    checked: &Checked,
) -> std::collections::BTreeMap<(String, String), String> {
    checked
        .enums
        .iter()
        .flat_map(|(enum_name, constructors)| {
            constructors.iter().map(move |constructor| {
                (
                    (enum_name.clone(), constructor.clone()),
                    plan::symmetry_model_value(checked, enum_name, constructor),
                )
            })
        })
        .collect()
}

pub(crate) fn lower_with_symmetric_values(
    source: &source::Model,
    name: &str,
    checked: &Checked,
    symmetric_values: &std::collections::BTreeMap<(String, String), String>,
    options: super::CompileOptions,
) -> ast::Result<tla::Module> {
    lower_with_mode(
        source,
        name,
        checked,
        None,
        options,
        Some(symmetric_values),
        false,
    )
}

pub(crate) fn lower_with_workarounds(
    source: &source::Model,
    name: &str,
    checked: &Checked,
    options: super::CompileOptions,
) -> ast::Result<tla::Module> {
    lower_with_mode(source, name, checked, None, options, None, false)
}

pub(crate) fn lower_apalache(
    source: &source::Model,
    name: &str,
    checked: &Checked,
    list_bounds: &super::list_bounds::Bounds,
    heap_mb: usize,
    options: super::CompileOptions,
    inductive: bool,
) -> ast::Result<tla::Module> {
    lower_with_mode(
        source,
        name,
        checked,
        Some((list_bounds, heap_mb)),
        options,
        None,
        inductive,
    )
}

mod mapped_asserts;
mod module;
mod module_features;
mod passes;
mod rewrite_hooks;
use module::lower_with_mode;
pub(crate) use passes::{order_dependent_fields, reachable_nodes};
pub(crate) use sharing::children as children_of;
mod actions;
mod arena;
mod assumptions;
mod bitwise;
mod distinct_binders;
mod expression;
mod fold_operators;
mod folds;
mod inductive_start;
mod library;
mod map_literal_keys;
mod map_sum;
mod ordering;
mod recursion_unroll;
mod refinements;
mod runtime_boolean;
mod runtime_calls;
mod runtime_checks;
mod runtime_choices;
mod runtime_dependencies;
mod runtime_flags;
mod runtime_folds;
mod runtime_order;
mod runtime_rename;
mod runtime_sharing;
mod runtime_writes;
mod scenario;
mod sharing;
mod special;
mod state_reads;
mod substitution;
mod typed_tuples;
mod typed_variants;
mod values;

mod specification;
mod step_properties;
use step_properties::{checked_step, step_action_operators};

mod special_functions;
mod special_library;
mod special_list_domains;
mod special_list_order;
mod special_list_transforms;
mod special_lists;
mod special_maps;
mod special_numbers;
mod special_records;
mod special_sets;
mod special_temporal;
mod strict_args;
pub(super) use strict_args::action_reads;
