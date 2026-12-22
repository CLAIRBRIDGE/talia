use super::{
    graph::{Coverage, ExprId, GapId, InstanceId, ResolvedCallee, ScopeId, SymbolId},
    source::ModuleId,
};
use crate::tla_input::raw::SourceSpan;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ActualOrigin {
    Explicit,
    Default,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ActualArity {
    ExactArity,
    DeferredArity,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ActualValue {
    Expression(ExprId),
    Operator(ResolvedCallee),
    Lambda(ExprId),
    Unresolved(Coverage),
}
#[derive(Clone, Debug)]
pub struct Actual {
    pub declaration: SymbolId,
    pub origin: ActualOrigin,
    pub value: ActualValue,
    pub declared_arity: usize,
    pub actual_arity: Option<usize>,
    pub arity: ActualArity,
    pub scope: ScopeId,
    pub span: SourceSpan,
    pub coverage: Coverage,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InstanceLevelRule {
    L7Ceiling,
    L8Capability,
    L9Links,
    L10Composition,
    L11Constancy,
}
#[derive(Clone, Debug)]
pub struct PendingLevelObligation {
    pub rule: InstanceLevelRule,
    pub instance: InstanceId,
    pub target: ModuleId,
    pub declaration: Option<SymbolId>,
    pub actual: Option<ActualValue>,
    pub unknown: String,
    pub gaps: Vec<GapId>,
    pub known_bound: Option<super::signatures::Level>,
    pub known_minimum: Option<(
        super::signatures::ParameterPosition,
        super::signatures::Level,
    )>,
    pub known_link: Option<super::signatures::ParameterLink>,
    pub span: SourceSpan,
}
#[derive(Clone, Debug)]
pub struct InstanceCopy {
    pub instance: InstanceId,
    pub source: SymbolId,
    pub copy: SymbolId,
    pub private: bool,
}
#[derive(Clone, Debug)]
pub struct CheckedInstance {
    pub id: InstanceId,
    pub target: ModuleId,
    pub site: ScopeId,
    pub insertion_scope: ScopeId,
    pub formals: Vec<SymbolId>,
    pub actuals: Vec<Actual>,
    pub marker: Option<SymbolId>,
    pub exports: Vec<SymbolId>,
    pub private_dependencies: Vec<SymbolId>,
    pub copies: Vec<InstanceCopy>,
    pub pending_levels: Vec<PendingLevelObligation>,
    pub local: bool,
    pub span: SourceSpan,
    pub binding_coverage: Coverage,
    pub coverage: Coverage,
}
