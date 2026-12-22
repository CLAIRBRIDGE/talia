use super::core::{Signature, SymbolId, ValueType};
use crate::ast::Span;

#[derive(Clone, Debug)]
pub struct Symbol {
    pub source_name: String,
    pub generated_name: String,
    pub origin: Span,
    pub ty: Option<ValueType>,
    pub signature: Option<Signature>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Id(pub usize);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unary {
    Not,
    Neg,
    Always,
    Eventually,
    Domain,
    Unchanged,
    PowerSet,
    BigUnion,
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
    Implies,
    Range,
    In,
    NotIn,
    Union,
    Intersect,
    Difference,
    SubsetEq,
    Concat,
    Override,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Builtin {
    Int,
    Boolean,
    String,
    Assert,
    Cardinality,
    Append,
    Head,
    Tail,
    Len,
    Seq,
    SubSeq,
    SelectSeq,
    Variant,
    VariantTag,
    VariantGetUnsafe,
    MkSeq,
    ApaFoldSet,
    FoldFunctionOnSet,
    Plus,
    ApaFoldSeqLeft,
    Permutations,
    SortSeq,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Literal {
    Int(String),
    Bool(bool),
    String(String),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    Literal(Literal),
    Name(SymbolId),
    Builtin(Builtin),
    Prime(SymbolId),
    After(Id),
    Unary(Unary, Id),
    Binary(Binary, Id, Id),
    And(Vec<Id>),
    Or(Vec<Id>),
    Tuple(Vec<Id>),
    Record(Vec<(String, Id)>),
    FunctionLiteral(Vec<(Id, Id)>),
    RecordSet(Vec<(String, Id)>),
    FunctionSet {
        domain: Id,
        range: Id,
    },
    Lambda {
        parameters: Vec<SymbolId>,
        body: Id,
    },
    Except {
        source: Id,
        fields: Vec<(String, Id)>,
    },
    FunctionExcept {
        source: Id,
        entries: Vec<(Vec<Id>, Id)>,
    },
    Set(Vec<Id>),
    Call(Id, Vec<Id>),
    Enabled(Id),
    If {
        condition: Id,
        yes: Id,
        no: Id,
    },
    Index(Id, Id),
    Field(Id, String),
    Map {
        binders: Vec<(SymbolId, Id)>,
        value: Id,
    },
    SetFilter {
        binder: SymbolId,
        domain: Id,
        predicate: Id,
    },
    SetMapCartesian {
        binders: Vec<(SymbolId, Id)>,
        value: Id,
    },
    SetMap {
        binders: Vec<(SymbolId, Id)>,
        value: Id,
        predicate: Option<Id>,
    },
    Quant {
        universal: bool,
        binder: SymbolId,
        domain: Id,
        value: Id,
    },
    Choose {
        binder: SymbolId,
        domain: Id,
        predicate: Id,
    },
    Case(Vec<(Option<Id>, Id)>),
    Let {
        bindings: Vec<(SymbolId, Id)>,
        value: Id,
    },
    LetOperator {
        name: SymbolId,
        parameters: Vec<SymbolId>,
        body: Id,
        value: Id,
    },
    LetFunction {
        name: SymbolId,
        binder: SymbolId,
        domain: Id,
        body: Id,
        value: Id,
    },
    Stutter {
        action: Id,
        frame: Id,
    },
    TemporalStep {
        persistent: bool,
        action: Id,
        frame: Id,
    },
    Fairness {
        strong: bool,
        frame: Id,
        action: Id,
    },
}
#[derive(Clone, Debug)]
pub struct Node {
    pub kind: Kind,
    pub origin: Span,
}
#[derive(Clone, Debug)]
pub struct Definition {
    pub name: SymbolId,
    pub parameters: Vec<SymbolId>,
    pub value: Id,
    pub authored: bool,
    pub assume: bool,
}
#[derive(Clone, Debug)]
pub struct StateRead {
    pub property: String,
    pub operator: String,
}

#[derive(Clone, Debug)]
pub struct Module {
    pub name: String,
    pub apalache: bool,
    pub symbols: Vec<Symbol>,
    pub expressions: Vec<Node>,
    pub definitions: Vec<Definition>,
    pub constants: Vec<SymbolId>,
    pub variables: Vec<SymbolId>,
    pub recursive: std::collections::BTreeSet<SymbolId>,
    pub uses_sequences: bool,
    pub uses_variants: bool,
    pub uses_apalache: bool,
    pub records: std::collections::BTreeMap<SymbolId, Vec<(String, super::core::ValueType)>>,
    pub record_constructors: std::collections::BTreeMap<
        SymbolId,
        std::collections::BTreeMap<String, Vec<(String, super::core::ValueType)>>,
    >,
    pub source_expressions: Vec<(super::core::ExprId, Id)>,
    pub runtime_checks: Vec<crate::artifact::RuntimeCheck>,
    pub state_reads: Vec<StateRead>,
    pub text_moved: bool,
    pub name_order: Option<Vec<crate::plan::name_order::Item>>,
    pub ledger: Ledger,
    pub rewrites: Option<Box<super::rewrites::Log>>,
}

#[derive(Clone, Debug, Default)]
pub struct Ledger {
    pub mode: super::EmitterFacts,
    pub entries: Vec<Fact>,
    pub sets: Vec<Id>,
    pub strict_tla: bool,
    pub unforced: Vec<(crate::artifact::Unforced, Span)>,
}

impl Ledger {
    pub fn new(mode: super::EmitterFacts, strict_tla: bool) -> Self {
        Self {
            mode,
            entries: vec![],
            sets: vec![],
            strict_tla,
            unforced: vec![],
        }
    }
}

#[derive(Clone, Debug)]
pub struct Fact {
    pub rule: &'static str,
    pub class: FactClass,
    pub origin: Span,
    pub fact: Option<Id>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FactClass {
    State,
    Constant,
    Local,
    Static,
}

impl FactClass {
    pub fn name(self) -> &'static str {
        match self {
            Self::State => "state",
            Self::Constant => "constant",
            Self::Local => "local",
            Self::Static => "static",
        }
    }
}
impl Module {
    pub fn push(&mut self, kind: Kind, origin: &Span) -> Id {
        let id = Id(self.expressions.len());
        self.expressions.push(Node {
            kind,
            origin: origin.clone(),
        });
        id
    }
    pub fn name(&self, id: SymbolId) -> &str {
        &self.symbols[id.0].generated_name
    }
}
