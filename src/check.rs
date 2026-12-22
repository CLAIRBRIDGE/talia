mod type_keys;
mod types;
pub use types::{Ty, Type, Types};
mod model;
pub(crate) use model::ImplicitCall;
pub use model::{Checked, Record, SymmetryScenario, SymmetrySet};
mod membership;
pub(crate) use membership::canonicalize_negated_memberships;
mod view_safety;
pub use view_safety::{
    SpecView, ViewReason, ViewSafety, drop_views, spec_view_safety, view_safety,
};
mod evaluation_order;
mod view_warnings;
mod warnings;
#[cfg(any(feature = "native", target_arch = "wasm32"))]
pub(crate) use evaluation_order::visits_in_another_order;
#[cfg(feature = "native")]
pub(crate) use warnings::precedence_rewrites;
pub use warnings::{
    CheckWarning, CheckWarningKind, canonicalize_property_prime_syntax,
    canonicalize_warning_syntax, warnings,
};
pub(crate) use warnings::{authored_precedence_rewrites, authored_syntax_declarations};
mod indexed_reach;
pub(crate) use indexed_reach::refused_in as indexed_reach_refused;
mod pipeline;
pub use pipeline::{check, check_with_names};

mod diagnostics;
pub(crate) use diagnostics::{bare_builtin_call, namespace_builtin};
use diagnostics::{
    builtin_arity, expression_label, join_or, kind_phrase, unknown_name, unprefixed_builtin,
    unprefixed_kinds, wrong_selector_message,
};
mod expression_keys;
use expression_keys::{authored_key, stable_option_read};
pub use expression_keys::{call_name, expression_key};
mod fair_patterns;
pub(crate) use fair_patterns::{
    checked_constructor_count, declared_constructor_count, fair_pattern_error,
};
mod temporal;
pub use temporal::TEMPORAL_STEP_PLACEMENT;
pub(crate) use temporal::{
    block_is_step_invariant, block_reads_action_outside_enabled, block_reads_after,
    expr_reads_action_bound, expr_reads_after, expr_tests_action, temporal_step_form,
    temporal_step_spans,
};
pub(crate) mod scoped;
pub(crate) use scoped::Bound;
mod step_names;
pub(crate) use step_names::step_names;
use temporal::{stepful_temporal_properties, validate_temporal_steps};
mod names;
use names::{
    collect_type_variables, is_type_variable, validate_authored_names, validate_parameters,
    validate_type_parameters,
};
#[cfg(feature = "native")]
pub(crate) use names::{pascal_case, snake_case, to_pascal_case, to_snake_case};
pub(crate) use names::{validate_snake_name, validate_written_names};
mod binding_names;
use binding_names::{validate_block_names, validate_expression_names, validate_statement_names};
mod generic_calls;
use generic_calls::{collect_generic_actuals, recursive_calls, type_syntax_key};
mod references;
use references::collect_action_writes;
pub use references::references;
mod annotations;
mod bindings;
pub(crate) use bindings::constructor_name_help;
mod builtins;
mod calls;
mod declarations;
mod deferred;
mod dependencies;
mod enabled;
mod enabled_cycles;
mod expressions;
mod narrowing;
mod operators;
mod primes;
mod records;
mod recursion_shrink;
mod recursive_types;
mod specifications;
mod statements;
pub(crate) use primes::{PrimeRewrite, canonicalize_property_primes};

mod monomorphize;

mod normalize;

mod precedence;

pub(crate) use precedence::PrecedenceRewrite;

mod map_keys;
pub(crate) use map_keys::repeated_key_message;
mod spec;

mod symmetry;

pub use spec::{Fairness, FairnessKind, validate_spec};

#[cfg(feature = "native")]
#[doc(hidden)]
pub use spec::evaluate_constant as compile_time_constant;

use crate::ast::*;

use std::collections::{BTreeMap, BTreeSet, HashMap};

mod scope_map;
use scope_map::ScopeMap;
type Env = ScopeMap<Ty>;

struct Checker<'a> {
    declarations: &'a [Decl],
    model: Checked,
    indices: BTreeMap<String, usize>,
    cases: Vec<(Ty, Vec<String>, Span)>,
    prime_context: PrimeContext,
    deferred: Vec<Deferred>,
    ordered_types: Vec<(String, Ty, Span)>,
    checking_function: Option<String>,
    checking_action: Option<String>,
    enabled_allowed: bool,
    synthetic_eval: bool,
    let_values: ScopeMap<Expr>,
    record_schemas: BTreeMap<String, std::sync::Arc<records::Schema>>,
    narrowed_options: FactSet,
    parameterized_constructor_uses: Vec<(Ty, Span, String, String)>,
    unreachable_uses: Vec<(Ty, Span)>,
    map_literals: BTreeMap<Span, map_keys::LiteralKeys>,
    step_names: BTreeSet<String>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PrimeContext {
    Forbidden,
    Next,
    StepInvariant,
    Reach,
    Temporal,
    TemporalStep,
}

impl PrimeContext {
    fn reads_steps(self) -> bool {
        matches!(self, Self::StepInvariant | Self::TemporalStep)
    }
}

#[derive(Clone)]
enum DeferredKind {
    Call {
        name: String,
        arguments: Vec<Expr>,
        actuals: Vec<Ty>,
        callee_span: Span,
    },
    Member {
        field: String,
    },
    Contains {
        element: Ty,
    },
    Index {
        key: Ty,
    },
    Position {
        position: usize,
    },
}

#[derive(Clone)]
struct Deferred {
    kind: DeferredKind,
    selector: Ty,
    result: Ty,
    selector_name: String,
    span: Span,
}

#[derive(Clone, Copy)]
enum BodyKind {
    Action,
    Update,
    Branch,
    Step,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct NegatedMembershipRewrite {
    pub span: Span,
    pub canonical: String,
}

mod expression_calls;
mod expression_cases;
mod expression_members;
mod expression_names;

mod declaration_inference;
mod declaration_registration;
mod declaration_validation;

mod cost_warnings;

pub(crate) use symmetry::visit::visit_expr as visit_syntax_expression;

mod fact_set;
use fact_set::FactSet;

pub(crate) use symmetry::visit::visit_declaration as visit_syntax_declaration;
mod declaration_parts;
pub(crate) use declaration_parts::visit_declaration_parts;
pub(crate) use symmetry::visit::visit_expr as visit_syntax_expr;
