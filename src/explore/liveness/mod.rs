use super::*;
use crate::trace::{Diagnosis, FairnessDependency, TraceEnd};
use std::hash::Hash;

type FormulaId = u32;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct ExpressionRef<'a> {
    id: ExprId,
    bindings: Vec<(SymbolId, Value<'a>)>,
    substitutions: Vec<(SymbolId, Box<ExpressionRef<'a>>)>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Formula<'a> {
    True,
    False,
    Literal(ExpressionRef<'a>, bool),
    Step(ExpressionRef<'a>, bool, bool),
    And(FormulaId, FormulaId),
    Or(FormulaId, FormulaId),
    Next(FormulaId),
    Until(FormulaId, FormulaId),
    Release(FormulaId, FormulaId),
}

struct FormulaStore<'s, 'a> {
    explorer: &'s Explorer<'a>,
    scenario: &'s str,
    formulas: Vec<Formula<'a>>,
    ids: HashMap<Formula<'a>, FormulaId>,
    inlined_requires: Vec<(ExpressionRef<'a>, core::InlinedRequires)>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct TableauKey {
    old: BTreeSet<FormulaId>,
    next: BTreeSet<FormulaId>,
}

struct AutomatonState {
    old: BTreeSet<FormulaId>,
    successors: Vec<u32>,
}

struct Automaton {
    states: Vec<AutomatonState>,
    initial: Vec<u32>,
    untils: Vec<FormulaId>,
}

#[derive(Clone)]
struct ProductEdge {
    target: u32,
    system_edge: u32,
}

struct Product<'a> {
    vertices: Vec<ProductVertex<'a>>,
    adjacency: Vec<Vec<u32>>,
    edges: Vec<ProductEdge>,
    parents: Vec<Option<(u32, u32)>>,
    distances: Vec<u32>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct ProductVertex<'a> {
    state: u32,
    automaton: u32,
    index: Option<Value<'a>>,
}

#[derive(Clone)]
struct PropertyThread<'a> {
    binder: SymbolId,
    initial: Value<'a>,
}

struct AtomValues<'a> {
    literals: Vec<Vec<(usize, bool)>>,
    ids: HashMap<ExpressionRef<'a>, usize>,
    values: TruthValues<'a>,
}

struct StepValues<'a> {
    literals: Vec<Vec<(usize, bool)>>,
    ids: HashMap<(ExpressionRef<'a>, bool), usize>,
    values: TruthValues<'a>,
}

#[derive(Clone)]
pub(super) struct FairCondition<'a> {
    strong: bool,
    target: SymbolId,
    arguments: Vec<Value<'a>>,
    variables: Vec<usize>,
    group: usize,
    position: usize,
}

impl FairCondition<'_> {
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    pub(super) fn staging_bytes(&self) -> usize {
        2 * std::mem::size_of::<ActionInstance<'_>>()
            + self.arguments.len() * std::mem::size_of::<Value<'_>>()
    }

    pub(super) fn mark_values(&self, epoch: u64) {
        for value in &self.arguments {
            value.mark(epoch);
        }
    }
}

impl<'a> FairCondition<'a> {
    pub(in crate::explore) fn describe(&self, explorer: &Explorer<'a>) -> String {
        let name = explorer.model.symbol(self.target).source_name.clone();
        if self.arguments.is_empty() {
            return format!("fair {name}");
        }
        let arguments = self
            .arguments
            .iter()
            .map(|value| trace_value(explorer, value).human())
            .collect::<Vec<_>>();
        format!("fair {name}({})", arguments.join(", "))
    }
}

pub(super) struct FairGroup {
    dependency: FairnessDependency,
}

#[derive(Clone)]
struct ThreadFamily<'a> {
    conditions: BTreeMap<Value<'a>, FairCondition<'a>>,
    strong: bool,
    group: usize,
}

struct FairnessPlan<'a> {
    direct: Vec<FairCondition<'a>>,
    threaded: Vec<ThreadFamily<'a>>,
    groups: Vec<FairGroup>,
}

pub(super) enum AnnotatedQuotientSupport {
    Supported,
    PropertyQuantifier(String),
    Fairness(String),
}

struct Counterexample {
    trace: Trace,
    states: Vec<BTreeMap<String, trace::Value>>,
}

pub(super) struct LivenessResult {
    pub actual: Actual,
    pub trace: Option<Trace>,
    pub diagnosis: Option<Diagnosis>,
    pub depends_on: Vec<FairnessDependency>,
    pub dependency_note: Option<String>,
    pub error: Option<String>,
    pub reason: Option<String>,
}

pub(super) struct RefinementFairCondition<'a> {
    pub(super) strong: bool,
    pub(super) action: ExprId,
    pub(super) guard: ExprId,
    pub(super) parameters: Vec<SymbolId>,
    pub(super) guard_parameters: Vec<SymbolId>,
    pub(super) arguments: Vec<Value<'a>>,
}

mod formula;
mod tableau;
use tableau::tableau;
mod atoms;
#[path = "atoms_pass.rs"]
mod atoms_pass;
mod truth_values;
use truth_values::TruthValues;
mod product;
#[cfg(test)]
use product::product;
use product::residual_product;
use product::{built_product, residual_automaton};
mod tlc_view_rule;
mod view_trace;
#[cfg(test)]
mod view_trace_tests;
pub(super) use tlc_view_rule::TlcViewRule;
#[cfg(test)]
use view_trace::VIEW_STEP;
mod symmetry;
use symmetry::classify_fairness;
use symmetry::indexed_property;
use symmetry::invariant_expression;
use symmetry::invariant_expression_except;
use symmetry::invariant_value;
use symmetry::symmetry_domains;
mod quantifiers;
pub(super) use quantifiers::supports_annotated_quotient;
mod fairness;
pub(super) use fairness::fairness;
use fairness::fairness_action_name;
use fairness::first_unsupported_fairness;
pub(super) use fairness::matching_fairness_instances;
pub(crate) use fairness::step_cannot_take;
mod components;
use components::edge_matches;
use components::enabled;
use components::has_cycle;
use components::strongly_connected;
use components::threaded_bad_vertices;
mod acceptance;
mod acceptance_conditions;
mod cycle_search;
mod edge_log;
mod implicit;
mod paged_stack;
mod stack_meter;
mod system;
#[cfg(test)]
use acceptance::accepting_component;
use acceptance::shortest_path;
use implicit::Implicit;
mod implicit_check;
use implicit_check::{ImplicitOutcome, implicit_disjunct, small_counterexample};
mod small_product;
mod verdict;
use verdict::product_verdict;
mod prepared;
mod publish;
pub(super) use prepared::{
    EdgeBuilder, EdgeStep, PreparedAtoms, TAKEN_BITS, keep_rows_for_check, prepare_atoms,
};
mod counterexample;
mod lasso;
mod lasso_truth;
use counterexample::counterexample_trace;
pub(super) use lasso_truth::lasso_falsifies;
mod trace_edges;
use trace_edges::append_annotated_edge;
use trace_edges::append_edge;
use trace_edges::state_values;
mod checking;
pub(super) use checking::StartDecision;
pub(super) use checking::check;
pub(super) use checking::check_with_rule;
pub(super) use checking::holds_at_2253;
pub(super) use checking::start_decision;
mod stopped;
pub(super) use stopped::{stopped_always, stopped_not_checked};
mod refinement_conditions;
use refinement_conditions::refinement_edge_matches;
pub(super) use refinement_conditions::refinement_fair_conditions;
use refinement_conditions::refinement_guard_enabled;
mod refinement_check;
pub(super) use refinement_check::refinement_fairness_counterexample;

pub(super) fn files_bytes(graph: &Graph<'_>) -> usize {
    graph
        .liveness_atoms
        .as_ref()
        .map_or(0, |atoms| atoms.memory_bytes())
}

pub(super) fn tlc_view_rule(parity: bool, graph: &Graph<'_>) -> Option<TlcViewRule> {
    (parity && tlc_view_rule::applies(graph)).then(TlcViewRule::new)
}
mod lifted;
use lifted::add_lifted_vertex;
use lifted::body_failed;
use lifted::failed;
use lifted::lifted_refinement_edge_matches;
use lifted::lifted_refinement_guard_enabled;
use lifted::timed_out;
use lifted::timeout;
use lifted::unsupported;
#[cfg(test)]
mod tests;

#[cfg(test)]
mod tool_z3 {
    use super::*;
    mod cost_replay;
}
