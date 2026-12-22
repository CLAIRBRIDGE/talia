use serde::Serialize;
use std::{fmt, sync::Arc};

mod expressions;
pub use expressions::{Binder, Block, Expr, ExprKind, Pattern, PatternField};

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct Span {
    pub file: String,
    pub line: usize,
    pub column: usize,
    pub start: usize,
    pub end: usize,
    #[serde(skip)]
    pub node: Option<Arc<str>>,
}

impl fmt::Debug for Span {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut output = f.debug_struct("Span");
        output
            .field("file", &self.file)
            .field("line", &self.line)
            .field("column", &self.column)
            .field("start", &self.start)
            .field("end", &self.end);
        if let Some(node) = &self.node {
            output.field("node", node);
        }
        output.finish()
    }
}

impl Span {
    pub fn generated(&self, label: impl fmt::Display) -> Self {
        let node = match &self.node {
            Some(outer) => format!("{outer}/{label}"),
            None => label.to_string(),
        };
        Self {
            node: Some(node.into()),
            ..self.clone()
        }
    }
    pub fn through(&self, other: &Span) -> Self {
        Self {
            end: other.end,
            ..self.clone()
        }
    }
    pub fn error(&self, message: impl Into<String>) -> Diagnostic {
        Diagnostic {
            span: self.clone(),
            message: message.into(),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Diagnostic {
    pub span: Span,
    pub message: String,
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}:{}:{}: {}",
            self.span.file, self.span.line, self.span.column, self.message
        )
    }
}

impl std::error::Error for Diagnostic {}

pub type Result<T> = std::result::Result<T, Diagnostic>;

#[derive(Clone, Debug)]
pub struct Param {
    pub name: String,
    pub annotation: Option<TypeSyntax>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Constructor {
    pub name: String,
    pub fields: Vec<Param>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct TypeSyntax {
    pub name: String,
    pub args: Vec<TypeSyntax>,
    pub range: Option<Box<(Expr, Expr)>>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Update {
    pub target: Expr,
    pub value: Expr,
    pub guard: Option<Expr>,
    pub uniform: bool,
    pub primed: bool,
    pub span: Span,
}

#[derive(Clone)]
pub struct Next {
    pub updates: Vec<Update>,
    pub authored_updates: Vec<AuthoredWrite>,
    pub fragments: Vec<Expr>,
    pub conditional: bool,
}

impl fmt::Debug for Next {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("Next")
            .field("updates", &self.updates)
            .field("fragments", &self.fragments)
            .finish()
    }
}

#[derive(Clone, Debug)]
pub struct AuthoredWrite {
    pub target: Span,
    pub primed: bool,
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum StmtKind {
    Require(Expr),
    Assert {
        name: String,
        name_span: Span,
        condition: Block,
    },
    Let(String, Expr),
    Next(Next),
    Init(Update),
    Write(Update),
    Choose {
        binder: Option<(String, Option<Pattern>, Expr, Span)>,
        body: Vec<Stmt>,
    },
    Inline(Vec<Stmt>),
    Invoke(Expr),
}

#[derive(Clone, Debug)]
pub struct Assertion {
    pub name: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    Holds,
    Counterexample,
    Witness,
    Unreachable,
    Deadlock,
}

#[derive(Clone, Debug)]
pub struct Expectation {
    pub outcome: Outcome,
    pub targets: Vec<String>,
    pub target_spans: Vec<Span>,
    pub properties: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Allowance {
    pub value: String,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct SpannedName {
    pub name: String,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct FairnessClause {
    pub strong: bool,
    pub target: Expr,
    pub variables: Option<Vec<SpannedName>>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct RunClause {
    pub scenarios: Vec<SpannedName>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ConstraintClause {
    pub target: SpannedName,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ActionConstraintClause {
    pub value: Expr,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct CheckClause {
    pub properties: Vec<SpannedName>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct SymmetryClause {
    pub sets: Vec<SpannedName>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct RefinementClause {
    pub target: SpannedName,
    pub span: Span,
    pub instance: Option<String>,
    pub init: Option<String>,
    pub step: Option<String>,
    pub abstract_spec: Option<String>,
    pub index_domain: Option<String>,
    pub fairness: Vec<RefinementFairness>,
    pub fairness_note: Option<String>,
}

#[derive(Clone, Debug)]
pub struct RefinementFairness {
    pub strong: bool,
    pub action: String,
    pub guard: String,
    pub arguments: Vec<String>,
    pub values: Option<String>,
    pub index_domain: Option<String>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Decl {
    pub name: String,
    pub name_span: Span,
    pub type_parameters: Vec<SpannedName>,
    pub kind: DeclKind,
    pub span: Span,
    pub public: bool,
    pub expectations: Vec<Expectation>,
    pub allowances: Vec<Allowance>,
    pub env: bool,
    pub synthetic_eval: bool,
    pub process: Option<Box<ProcessStages>>,
}

#[derive(Clone, Debug)]
pub struct ProcessStages {
    pub process: String,
    pub unreached: Vec<SpannedName>,
}

#[derive(Clone, Debug)]
pub struct Function {
    pub parameters: Vec<Param>,
    pub result: Option<TypeSyntax>,
    pub requires: Option<Expr>,
    pub decreases: Option<Expr>,
    pub body: Block,
}

#[derive(Clone, Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "Boxing the function payload would change public DeclKind::Fn constructors and patterns"
)]
pub enum DeclKind {
    Enum(Vec<String>),
    Record {
        constructor: String,
        fields: Vec<Param>,
    },
    Message(Vec<Constructor>),
    Param(Option<TypeSyntax>),
    Const(Expr, Option<TypeSyntax>),
    Derived(Expr),
    State {
        domain: Option<Expr>,
        annotation: Option<TypeSyntax>,
    },
    Init(Vec<Stmt>),
    Fn(Function),
    Action(Vec<Param>, Vec<Stmt>),
    Update(Vec<Param>, Vec<Stmt>),
    Branch(Vec<Param>, Vec<Stmt>),
    Step(Vec<Stmt>),
    Property(String, Block),
    Assume(Block),
    Spec {
        alias: Option<String>,
        body: Option<Block>,
        fairness: Vec<FairnessClause>,
        refinements: Vec<RefinementClause>,
        symmetry: Option<SymmetryClause>,
        runs: Vec<RunClause>,
        constraints: Vec<ConstraintClause>,
        action_constraints: Vec<ActionConstraintClause>,
        view: Option<ConstraintClause>,
        checks: Vec<CheckClause>,
    },
    Scenario {
        spec: Option<String>,
        values: Vec<(String, Expr)>,
    },
}
