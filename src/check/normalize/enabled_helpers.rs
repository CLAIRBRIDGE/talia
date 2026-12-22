use super::*;

pub(super) fn is_internal_call(expression: &Expr, name: &str) -> bool {
    matches!(
        &expression.kind,
        ExprKind::Call(callee, _) if matches!(&callee.kind, ExprKind::Name(callee) if callee == name)
    )
}

pub(super) fn declaration_uses_enabled(declaration: &Decl) -> bool {
    fn contains(expression: &Expr) -> bool {
        crate::stack::maybe_grow(|| contains_inner(expression))
    }

    fn contains_inner(expression: &Expr) -> bool {
        if is_internal_call(expression, "$enabled") {
            return true;
        }
        match &expression.kind {
            ExprKind::Unary(_, value)
            | ExprKind::Parenthesized(value)
            | ExprKind::After(value)
            | ExprKind::Member(value, _)
            | ExprKind::Position(value, _) => contains(value),
            ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                contains(left) || contains(right)
            }
            ExprKind::Call(callee, arguments) => contains(callee) || arguments.iter().any(contains),
            ExprKind::Tuple(values) => values.iter().any(contains),
            ExprKind::Record { copy, fields, .. } => {
                copy.as_deref().is_some_and(contains)
                    || fields.iter().any(|(_, value, _)| contains(value))
            }
            ExprKind::Slice(value, start, stop) => {
                contains(value)
                    || start.as_deref().is_some_and(contains)
                    || stop.as_deref().is_some_and(contains)
            }
            ExprKind::MapLiteral { spread, entries } => {
                spread.as_deref().is_some_and(contains)
                    || entries
                        .iter()
                        .any(|(key, value)| contains(key) || contains(value))
            }
            ExprKind::Map { binders, value }
            | ExprKind::SetFilter {
                binders,
                predicate: value,
            }
            | ExprKind::ListFilter {
                binders,
                predicate: value,
            } => binders.iter().any(|binder| contains(&binder.domain)) || block(value),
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
                binders.iter().any(|binder| contains(&binder.domain))
                    || contains(value)
                    || predicate.as_deref().is_some_and(block)
            }
            ExprKind::Quant { domain, value, .. } => contains(domain) || block(value),
            ExprKind::Lambda(_, _, value) | ExprKind::Temporal(_, value) => block(value),
            ExprKind::Case(value, arms) => {
                contains(value) || arms.iter().any(|(_, arm)| block(arm))
            }
            ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::String(_)
            | ExprKind::Unreachable(_)
            | ExprKind::Name(_)
            | ExprKind::Prime(_) => false,
        }
    }
    fn block(block: &Block) -> bool {
        block.bindings.iter().any(|(_, value)| contains(value)) || contains(&block.value)
    }
    fn statements(body: &[Stmt]) -> bool {
        body.iter().any(|statement| match &statement.kind {
            StmtKind::Require(value) | StmtKind::Let(_, value) | StmtKind::Invoke(value) => {
                contains(value)
            }
            StmtKind::Assert { condition, .. } => block(condition),
            StmtKind::Next(next) => {
                next.updates.iter().any(|update| contains(&update.value))
                    || next
                        .updates
                        .iter()
                        .any(|update| update.guard.as_ref().is_some_and(contains))
                    || next.fragments.iter().any(contains)
            }
            StmtKind::Init(update) | StmtKind::Write(update) => {
                contains(&update.value) || update.guard.as_ref().is_some_and(contains)
            }
            StmtKind::Choose { binder, body } => {
                binder
                    .as_ref()
                    .is_some_and(|(_, _, domain, _)| contains(domain))
                    || statements(body)
            }
            StmtKind::Inline(body) => statements(body),
        })
    }
    match &declaration.kind {
        DeclKind::Const(value, _) | DeclKind::Derived(value) => contains(value),
        DeclKind::State { domain, annotation } => {
            domain.as_ref().is_some_and(contains)
                || annotation
                    .as_ref()
                    .and_then(|annotation| annotation.range.as_deref())
                    .is_some_and(|bounds| contains(&bounds.0) || contains(&bounds.1))
        }
        DeclKind::Param(annotation) => annotation
            .as_ref()
            .and_then(|annotation| annotation.range.as_deref())
            .is_some_and(|bounds| contains(&bounds.0) || contains(&bounds.1)),
        DeclKind::Fn(function) => {
            function.requires.as_ref().is_some_and(contains)
                || function.decreases.as_ref().is_some_and(contains)
                || block(&function.body)
        }
        DeclKind::Init(body)
        | DeclKind::Action(_, body)
        | DeclKind::Update(_, body)
        | DeclKind::Branch(_, body)
        | DeclKind::Step(body) => statements(body),
        DeclKind::Property(_, body) | DeclKind::Assume(body) => block(body),
        DeclKind::Spec { body, .. } => body.as_ref().is_some_and(block),
        DeclKind::Scenario { values, .. } => values.iter().any(|(_, value)| contains(value)),
        DeclKind::Enum(_) | DeclKind::Record { .. } | DeclKind::Message(_) => false,
    }
}

pub(super) fn enabled_helper(declaration: &Decl) -> Option<(String, Decl)> {
    let parameters = match &declaration.kind {
        DeclKind::Action(parameters, _)
        | DeclKind::Branch(parameters, _)
        | DeclKind::Update(parameters, _) => parameters.clone(),
        DeclKind::Step(_) => Vec::new(),
        _ => return None,
    };
    let target = if parameters.is_empty() {
        Expr {
            kind: ExprKind::Name(declaration.name.clone()),
            span: declaration.span.clone(),
        }
    } else {
        Expr {
            kind: ExprKind::Call(
                Box::new(Expr {
                    kind: ExprKind::Name(declaration.name.clone()),
                    span: declaration.span.clone(),
                }),
                parameters
                    .iter()
                    .map(|parameter| Expr {
                        kind: ExprKind::Name(parameter.name.clone()),
                        span: parameter.span.clone(),
                    })
                    .collect(),
            ),
            span: declaration.span.clone(),
        }
    };
    let guard = Expr {
        kind: ExprKind::Call(
            Box::new(Expr {
                kind: ExprKind::Name("$guard".into()),
                span: declaration.span.clone(),
            }),
            vec![target],
        ),
        span: declaration.span.clone(),
    };
    let name = format!("$enabled${}", declaration.name);
    Some((
        declaration.name.clone(),
        Decl {
            name,
            name_span: declaration.name_span.clone(),
            type_parameters: Vec::new(),
            kind: DeclKind::Fn(Function {
                parameters,
                result: Some(TypeSyntax {
                    name: "Bool".into(),
                    args: Vec::new(),
                    range: None,
                    span: declaration.span.clone(),
                }),
                requires: None,
                decreases: None,
                body: Block {
                    bindings: Vec::new(),
                    value: guard,
                    span: declaration.span.clone(),
                },
            }),
            span: declaration.span.clone(),
            public: false,
            expectations: Vec::new(),
            allowances: Vec::new(),
            env: false,
            synthetic_eval: false,
            process: None,
        },
    ))
}
