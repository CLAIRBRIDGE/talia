pub use super::instance_graph::*;
use super::source::{ModuleId, SourceId};
use crate::tla_input::raw::{RawDeclaration, RawExpr, RawUnit, SourceSpan};

macro_rules! identity {
    ($($name:ident),*) => {$(
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
        pub struct $name(pub(super) usize);
    )*};
}
identity!(
    ScopeId,
    SymbolId,
    ExprId,
    InstanceId,
    StatementId,
    GapId,
    LanguageOpId
);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScopeRule {
    S1,
    S2,
    S3,
    S4,
    S5,
    S6,
    S7,
    S8,
    S9,
    S10,
    S11,
    S12,
    S13,
    S14,
    InstanceBoundary,
    L1,
    L2,
    L3,
    L4,
    L5,
    L6,
    L7,
    L8,
    L9,
    L10,
    L11,
    L12,
    L13,
    L14,
    L16,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Severity {
    Warning,
    Error,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coverage {
    Exact,
    RetainedGap(GapId),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ModuleConstancy {
    Constant,
    Nonconstant,
    RetainedGap(GapId),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymbolKind {
    Constant,
    Variable,
    Operator,
    Statement,
    Instance,
    Formal,
    Bound,
}
impl SymbolKind {
    pub(super) fn class(self) -> u8 {
        match self {
            Self::Constant | Self::Variable => 0,
            Self::Operator | Self::Instance => 1,
            Self::Statement => 2,
            Self::Formal | Self::Bound => 3,
        }
    }
    pub(super) fn description(self) -> &'static str {
        if matches!(
            self,
            Self::Operator | Self::Instance | Self::Formal | Self::Bound
        ) {
            "definition"
        } else {
            "declaration"
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclaredLevel {
    Constant,
    State,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Visibility {
    Public,
    Local,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OriginalDefinitionId {
    pub source: SourceId,
    pub span: SourceSpan,
    pub kind: SymbolKind,
}
#[derive(Clone, Debug)]
pub struct SymbolRecord {
    pub id: SymbolId,
    pub name: String,
    pub kind: SymbolKind,
    pub arity: usize,
    pub declared_level: Option<DeclaredLevel>,
    pub function_parameters: Option<usize>,
    pub owner: ModuleId,
    pub original: OriginalDefinitionId,
    pub binding_span: SourceSpan,
    pub name_span: SourceSpan,
    pub visibility: Visibility,
    pub formals: Vec<SymbolId>,
    pub body: Option<ExprId>,
    pub scope: ScopeId,
    pub recursive: bool,
    pub recursive_declaration: Option<SourceSpan>,
    pub recursive_section: Option<usize>,
    pub recursive_section_order: Option<usize>,
    pub recursive_recheck: bool,
    pub defined: bool,
    pub coverage: Coverage,
}
#[derive(Clone, Debug)]
pub struct ScopeContext {
    pub id: ScopeId,
    pub entries: Vec<(String, SymbolId)>,
    pub module_names: Vec<(String, SourceSpan, Coverage)>,
    pub parent: Option<ScopeId>,
    pub language_entries: Vec<(String, LanguageOpId)>,
    pub exports: Vec<SymbolId>,
    pub pending_instances: Vec<InstanceId>,
    pub(super) by_name: std::collections::HashMap<String, SymbolId>,
}
impl ScopeContext {
    pub fn entry(&self, name: &str) -> Option<SymbolId> {
        super::cost::visit(1);
        self.by_name.get(super::syntax::canonical(name)).copied()
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResolvedCallee {
    Language(LanguageOpId),
    Source(SymbolId),
}
#[derive(Clone, Debug)]
pub enum OccurrenceBinding {
    Bound(ResolvedCallee),
    PendingInstances(Vec<InstanceId>),
    Missing,
    SelectorView { base: SymbolId, selected: ExprId },
    RetainedSelector { base: Option<SymbolId> },
}
#[derive(Clone, Debug)]
pub struct ResolvedExpr {
    pub id: ExprId,
    pub constructor: String,
    pub syntax: Option<crate::tla_input::ast::Expr>,
    pub selector: Option<crate::tla_input::raw::RawSelector>,
    pub span: SourceSpan,
    pub occurrence: Option<OccurrenceBinding>,
    pub children: Vec<ExprId>,
    pub binders: Vec<SymbolId>,
    pub written_module: ModuleId,
    pub scope: ScopeId,
    pub coverage: Coverage,
}
#[derive(Clone, Debug)]
pub struct PendingInstance {
    pub id: InstanceId,
    pub owner: ModuleId,
    pub site: ScopeId,
    pub name: Option<String>,
    pub name_span: Option<SourceSpan>,
    pub span: SourceSpan,
    pub formals: Vec<RawDeclaration>,
    pub local: bool,
    pub syntax: RawExpr,
    pub target: Option<ModuleId>,
    pub coverage: Coverage,
}
#[derive(Clone, Debug)]
pub struct StatementRecord {
    pub id: StatementId,
    pub symbol: Option<SymbolId>,
    pub expression: Option<ExprId>,
    pub assumption: bool,
    pub span: SourceSpan,
    pub coverage: Coverage,
}
#[derive(Clone, Debug)]
pub struct LabelRecord {
    pub name: String,
    pub params: Vec<SymbolId>,
    pub active_binders: Vec<SymbolId>,
    pub set: usize,
    pub span: SourceSpan,
    pub body: ExprId,
}
#[derive(Clone, Debug)]
pub struct ModuleRecord {
    pub id: ModuleId,
    pub source: SourceId,
    pub context: ScopeId,
    pub exports: Vec<SymbolId>,
    pub units: Vec<RawUnit>,
    pub statements: Vec<StatementId>,
    pub instances: Vec<InstanceId>,
    pub coverage: Coverage,
}
#[derive(Clone, Debug)]
pub struct SemanticDiagnostic {
    pub severity: Severity,
    pub rule: ScopeRule,
    pub message: String,
    pub span: SourceSpan,
    pub kept: Option<SymbolId>,
    pub ignored: Option<SymbolId>,
    pub path: Vec<ModuleId>,
}
#[derive(Clone, Debug)]
pub struct ScopeGap {
    pub id: GapId,
    pub rule: ScopeRule,
    pub span: SourceSpan,
    pub reason: String,
}
#[derive(Clone, Debug, Default)]
pub struct ScopeGraph {
    pub modules: Vec<ModuleRecord>,
    pub contexts: Vec<ScopeContext>,
    pub language_context: Option<ScopeId>,
    pub symbols: Vec<SymbolRecord>,
    pub expressions: Vec<ResolvedExpr>,
    pub instances: Vec<PendingInstance>,
    pub checked_instances: Vec<CheckedInstance>,
    pub instance_copies: Vec<InstanceCopy>,
    pub statements: Vec<StatementRecord>,
    pub labels: Vec<LabelRecord>,
    pub diagnostics: Vec<SemanticDiagnostic>,
    pub gaps: Vec<ScopeGap>,
}
impl ScopeGraph {
    pub fn symbol(&self, id: SymbolId) -> &SymbolRecord {
        &self.symbols[id.0]
    }
    pub fn context(&self, id: ScopeId) -> &ScopeContext {
        &self.contexts[id.0]
    }
    pub fn module(&self, id: ModuleId) -> Option<&ModuleRecord> {
        self.modules.iter().find(|m| m.id == id)
    }
    pub fn errors(&self) -> impl Iterator<Item = &SemanticDiagnostic> {
        self.diagnostics
            .iter()
            .filter(|d| d.severity == Severity::Error)
    }
    pub fn lookup(&self, mut scope: ScopeId, name: &str) -> Option<SymbolId> {
        loop {
            let context = self.context(scope);
            if let Some(id) = context.entry(name) {
                return Some(id);
            }
            scope = context.parent?;
        }
    }
}
