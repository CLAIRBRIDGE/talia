use super::*;

#[derive(Clone, Debug)]
pub enum Literal {
    Int(String),
    Bool(bool),
    String(String),
    Enum { owner: SymbolId, variant: String },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unary {
    Not,
    Neg,
    Always,
    Eventually,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Binary {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Pow,
    Less,
    Greater,
    LessEqual,
    GreaterEqual,
    Equal,
    NotEqual,
    Equivalent,
    And,
    Or,
    Implies,
    Range,
}

#[derive(Clone, Debug)]
pub enum Pattern {
    Bool(bool),
    Enum {
        owner: SymbolId,
        variant: String,
    },
    Record {
        owner: SymbolId,
        constructor: String,
        bindings: Vec<(String, SymbolId)>,
        tagged: bool,
    },
    Tuple {
        bindings: Vec<(Vec<usize>, SymbolId)>,
    },
    Otherwise,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Literal(Literal),
    Name(SymbolId),
    Operator(SymbolId),
    Lambda {
        parameters: Vec<SymbolId>,
        body: ExprId,
    },
    Prime(SymbolId),
    After(ExprId),
    Unary(Unary, ExprId),
    Binary(Binary, ExprId, ExprId),
    Call(SymbolId, Vec<ExprId>),
    Apply(ExprId, Vec<ExprId>),
    Builtin(Builtin, Vec<ExprId>),
    Tuple(Vec<ExprId>),
    Index(ExprId, ExprId),
    Position(ExprId, usize),
    Field(ExprId, String),
    Record(Vec<(String, ExprId)>),
    Message {
        constructor: String,
        fields: Vec<(String, ExprId)>,
    },
    RecordUpdate {
        source: ExprId,
        fields: Vec<(String, ExprId)>,
    },
    MapLiteral(Vec<(ExprId, ExprId)>),
    MapUpdate {
        source: ExprId,
        entries: Vec<(ExprId, ExprId)>,
        fixed: bool,
    },
    Map {
        binders: Vec<(SymbolId, ExprId)>,
        value: ExprId,
    },
    SetFilter {
        binders: Vec<(SymbolId, ExprId)>,
        predicate: ExprId,
    },
    SetMap {
        binders: Vec<(SymbolId, ExprId)>,
        value: ExprId,
        predicate: Option<ExprId>,
    },
    Quant {
        universal: bool,
        binder: SymbolId,
        domain: ExprId,
        value: ExprId,
    },
    Case {
        value: ExprId,
        arms: Vec<(Pattern, ExprId)>,
    },
    Unreachable(String),
}

#[derive(Clone, Debug)]
pub struct Expression {
    pub kind: ExprKind,
    pub ty: ValueType,
    pub effect: Effect,
    pub origin: Span,
}
