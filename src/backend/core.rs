use crate::ast::Span;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SymbolId(pub usize);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExprId(pub usize);
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ActionId(pub usize);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InlinedRequires {
    pub function: SymbolId,
    pub condition: ExprId,
    pub source: Span,
}

#[derive(Clone, Debug)]
pub struct Model {
    pub names: crate::modules::NameTable,
    pub symbols: Vec<Symbol>,
    pub expressions: Vec<Expression>,
    pub actions: Vec<Action>,
    pub definitions: Vec<Definition>,
    pub states: Vec<SymbolId>,
    pub parameters: Vec<SymbolId>,
    pub scenario_integer_max: BTreeMap<SymbolId, i128>,
    pub scenario_integer_min: BTreeMap<SymbolId, i128>,
    pub scenario_list_max: BTreeMap<SymbolId, usize>,
    pub scenario_set_max: BTreeMap<SymbolId, usize>,
    pub scenario_list_capacity: usize,
    pub scenario_nested_list_max: BTreeMap<SymbolId, usize>,
    pub string_literals: BTreeSet<String>,
    pub fixed_domains: Vec<(SymbolId, ExprId)>,
    pub pattern_choice_domains: BTreeSet<ExprId>,
    pub ranges: Vec<Range>,
    pub refinements: BTreeMap<SymbolId, Refinement>,
    pub result_refinements: BTreeMap<SymbolId, Refinement>,
    pub lambda_results: BTreeMap<ExprId, Refinement>,
    pub function_contracts: BTreeMap<SymbolId, FunctionContract>,
    pub inlined_requires: BTreeMap<ExprId, Vec<InlinedRequires>>,
    pub recursive_calls: BTreeMap<ExprId, RecursiveCall>,
    pub value_calls: BTreeMap<ExprId, ExprId>,
    pub update_arguments: BTreeMap<SymbolId, BTreeSet<SymbolId>>,
    pub records: BTreeMap<SymbolId, RecordType>,
    pub source_declarations: Vec<SymbolId>,
    pub assertions: Vec<Assertion>,
}

mod stopped_form;
mod types;
pub use stopped_form::StoppedForm;
pub use types::Effect;
pub use types::FunctionContract;
pub use types::Level;
pub use types::Range;
pub use types::RecordType;
pub use types::RecursiveCall;
pub use types::Refinement;
pub use types::Signature;
pub use types::StructuralKind;
pub use types::Symbol;
pub use types::SymbolKind;
pub use types::ValueType;
mod expressions;
pub use expressions::Binary;
pub use expressions::ExprKind;
pub use expressions::Expression;
pub use expressions::Literal;
pub use expressions::Pattern;
pub use expressions::Unary;
mod builtins;
pub use builtins::Builtin;
pub use builtins::fold_intrinsic;
pub use builtins::fold_public;
pub use builtins::library_intrinsic;
mod actions;
pub use actions::Action;
pub use actions::ActionKind;
pub use actions::Assertion;
pub use actions::Definition;
pub use actions::DefinitionKind;
pub use actions::Entry;
pub use actions::Fairness;
pub use actions::Phase;
pub use actions::Updates;
pub use actions::Write;

mod model;
mod traversal;
