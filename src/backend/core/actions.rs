use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    Initial,
    Next,
}

#[derive(Clone, Debug)]
pub struct Entry {
    pub keys: Vec<ExprId>,
    pub value: ExprId,
    pub guard: Option<ExprId>,
    pub origin: Span,
}

#[derive(Clone, Debug)]
pub enum Write {
    Keep(SymbolId),
    Set {
        state: SymbolId,
        value: ExprId,
        origin: Span,
    },
    Uniform {
        state: SymbolId,
        binder: SymbolId,
        domain: ExprId,
        value: ExprId,
    },
    Entries {
        state: SymbolId,
        fixed: bool,
        entries: Vec<Entry>,
    },
}

#[derive(Clone, Debug)]
pub struct Updates {
    pub phase: Phase,
    pub writes: Vec<Write>,
    pub origin: Span,
}

#[derive(Clone, Debug)]
pub enum ActionKind {
    Updates(Updates),
    Guard {
        condition: ExprId,
        body: ActionId,
    },
    Choice(Vec<ActionId>),
    Bound {
        binder: SymbolId,
        domain: ExprId,
        body: ActionId,
    },
    Invoke(SymbolId, Vec<ExprId>),
    Assert {
        assertion: usize,
        condition: ExprId,
        body: ActionId,
    },
}

#[derive(Clone, Debug)]
pub struct Action {
    pub kind: ActionKind,
    pub origin: Span,
}

#[derive(Clone, Debug)]
pub struct Assertion {
    pub name: String,
    pub origin: Span,
}

#[derive(Clone, Debug)]
pub enum DefinitionKind {
    Value(ExprId),
    Assume(ExprId),
    Reach(ExprId),
    Function {
        parameters: Vec<SymbolId>,
        body: ExprId,
    },
    Action {
        parameters: Vec<SymbolId>,
        body: ActionId,
    },
    Init(ActionId),
    Enum(Vec<String>),
    Spec {
        init: SymbolId,
        step: SymbolId,
        fairness: Vec<Fairness>,
        constraints: Vec<SymbolId>,
        action_constraints: Vec<ExprId>,
        view: Option<SymbolId>,
    },
}

#[derive(Clone, Debug)]
pub struct Fairness {
    pub strong: bool,
    pub target: SymbolId,
    pub arguments: Vec<ExprId>,
    pub bounds: Vec<(SymbolId, ExprId)>,
    pub variables: Vec<SymbolId>,
    pub origin: Span,
}

#[derive(Clone, Debug)]
pub struct Definition {
    pub symbol: SymbolId,
    pub kind: DefinitionKind,
}
