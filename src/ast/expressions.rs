use super::*;

#[derive(Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

impl Clone for Expr {
    fn clone(&self) -> Self {
        crate::stack::maybe_grow(|| Self {
            kind: self.kind.clone(),
            span: self.span.clone(),
        })
    }
}

impl Drop for Expr {
    fn drop(&mut self) {
        fn push_block(block: Block, pending: &mut Vec<Expr>) {
            pending.extend(block.bindings.into_iter().map(|(_, value)| value));
            pending.push(block.value);
        }

        fn push_binders(binders: Vec<Binder>, pending: &mut Vec<Expr>) {
            pending.extend(binders.into_iter().map(|binder| binder.domain));
        }

        fn push_kind(kind: ExprKind, pending: &mut Vec<Expr>) {
            match kind {
                ExprKind::Parenthesized(value)
                | ExprKind::After(value)
                | ExprKind::Unary(_, value)
                | ExprKind::Member(value, _)
                | ExprKind::Position(value, _) => pending.push(*value),
                ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                    pending.push(*left);
                    pending.push(*right);
                }
                ExprKind::Call(callee, arguments) => {
                    pending.push(*callee);
                    pending.extend(arguments);
                }
                ExprKind::Tuple(values) => pending.extend(values),
                ExprKind::Record { copy, fields, .. } => {
                    pending.extend(copy.map(|value| *value));
                    pending.extend(fields.into_iter().map(|(_, value, _)| value));
                }
                ExprKind::Slice(value, start, stop) => {
                    pending.push(*value);
                    pending.extend(start.map(|value| *value));
                    pending.extend(stop.map(|value| *value));
                }
                ExprKind::MapLiteral { spread, entries } => {
                    pending.extend(spread.map(|value| *value));
                    for (key, value) in entries {
                        pending.push(key);
                        pending.push(value);
                    }
                }
                ExprKind::Map { binders, value }
                | ExprKind::SetFilter {
                    binders,
                    predicate: value,
                }
                | ExprKind::ListFilter {
                    binders,
                    predicate: value,
                } => {
                    push_binders(binders, pending);
                    push_block(*value, pending);
                }
                ExprKind::SetMap {
                    binders,
                    value,
                    predicate,
                }
                | ExprKind::ListMap {
                    binders,
                    value,
                    predicate,
                } => {
                    push_binders(binders, pending);
                    pending.push(*value);
                    if let Some(predicate) = predicate {
                        push_block(*predicate, pending);
                    }
                }
                ExprKind::Quant { domain, value, .. } => {
                    pending.push(*domain);
                    push_block(*value, pending);
                }
                ExprKind::Lambda(_, _, body) | ExprKind::Temporal(_, body) => {
                    push_block(*body, pending);
                }
                ExprKind::Case(value, arms) => {
                    pending.push(*value);
                    for (_, block) in arms {
                        push_block(block, pending);
                    }
                }
                ExprKind::Int(_)
                | ExprKind::Bool(_)
                | ExprKind::String(_)
                | ExprKind::Unreachable(_)
                | ExprKind::Name(_)
                | ExprKind::Prime(_) => {}
            }
        }

        let mut pending = Vec::new();
        push_kind(
            std::mem::replace(&mut self.kind, ExprKind::Bool(false)),
            &mut pending,
        );
        while let Some(mut expression) = pending.pop() {
            push_kind(
                std::mem::replace(&mut expression.kind, ExprKind::Bool(false)),
                &mut pending,
            );
        }
    }
}

impl Expr {
    pub fn unparenthesized(&self) -> &Self {
        let mut current = self;
        while let ExprKind::Parenthesized(inner) = &current.kind {
            current = inner;
        }
        current
    }

    pub fn unparenthesized_mut(&mut self) -> &mut Self {
        let mut current = std::ptr::from_mut(self);
        // SAFETY: `current` starts as the unique borrow of `self` and only
        // advances into the uniquely borrowed boxed child. No earlier pointer
        // is read or written after advancing.
        unsafe {
            loop {
                match &mut (*current).kind {
                    ExprKind::Parenthesized(inner) => current = std::ptr::from_mut(inner.as_mut()),
                    _ => return &mut *current,
                }
            }
        }
    }
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Int(String),
    Bool(bool),
    String(String),
    Name(String),
    Prime(String),
    Parenthesized(Box<Expr>),
    After(Box<Expr>),
    Unary(String, Box<Expr>),
    Binary(String, Box<Expr>, Box<Expr>),
    Call(Box<Expr>, Vec<Expr>),
    Tuple(Vec<Expr>),
    Record {
        constructor: String,
        copy: Option<Box<Expr>>,
        fields: Vec<(String, Expr, Span)>,
    },
    Member(Box<Expr>, String),
    Position(Box<Expr>, usize),
    Index(Box<Expr>, Box<Expr>),
    Slice(Box<Expr>, Option<Box<Expr>>, Option<Box<Expr>>),
    MapLiteral {
        spread: Option<Box<Expr>>,
        entries: Vec<(Expr, Expr)>,
    },
    Map {
        binders: Vec<Binder>,
        value: Box<Block>,
    },
    SetFilter {
        binders: Vec<Binder>,
        predicate: Box<Block>,
    },
    SetMap {
        binders: Vec<Binder>,
        value: Box<Expr>,
        predicate: Option<Box<Block>>,
    },
    ListFilter {
        binders: Vec<Binder>,
        predicate: Box<Block>,
    },
    ListMap {
        binders: Vec<Binder>,
        value: Box<Expr>,
        predicate: Option<Box<Block>>,
    },
    Quant {
        universal: bool,
        binder: String,
        binder_span: Span,
        pattern: Option<Pattern>,
        domain: Box<Expr>,
        value: Box<Block>,
        temporal: bool,
    },
    Lambda(Vec<Param>, Option<TypeSyntax>, Box<Block>),
    Case(Box<Expr>, Vec<(Pattern, Block)>),
    Temporal(String, Box<Block>),
    Unreachable(String),
}

#[derive(Clone, Debug)]
pub struct Binder {
    pub name: String,
    pub span: Span,
    pub pattern: Option<Pattern>,
    pub domain: Expr,
}

#[derive(Clone, Debug)]
pub enum Pattern {
    Name(String),
    Tuple(Vec<Pattern>),
    Constructor {
        name: String,
        fields: Vec<PatternField>,
        rest: bool,
    },
}

impl Pattern {
    pub fn constructor_name(&self) -> &str {
        match self {
            Self::Name(name) | Self::Constructor { name, .. } => name,
            Self::Tuple(_) => "<tuple>",
        }
    }

    pub fn names_constructor(name: &str) -> bool {
        name.starts_with(|first: char| first.is_ascii_uppercase())
    }
}

impl From<&str> for Pattern {
    fn from(value: &str) -> Self {
        Self::Name(value.into())
    }
}

#[derive(Clone, Debug)]
pub struct PatternField {
    pub name: String,
    pub binding: String,
    pub named: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Block {
    pub bindings: Vec<(String, Expr)>,
    pub value: Expr,
    pub span: Span,
}
