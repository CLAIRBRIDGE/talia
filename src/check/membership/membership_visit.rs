use super::*;
fn block(block: &Block, output: &mut impl FnMut(&Expr)) {
    for (_, value) in &block.bindings {
        expression(value, output);
    }
    expression(&block.value, output);
}

fn binders(binders: &[Binder], output: &mut impl FnMut(&Expr)) {
    for binder in binders {
        expression(&binder.domain, output);
    }
}

fn expression(value: &Expr, output: &mut impl FnMut(&Expr)) {
    crate::stack::maybe_grow(|| expression_inner(value, output))
}

fn expression_inner(value: &Expr, output: &mut impl FnMut(&Expr)) {
    output(value);
    match &value.kind {
        ExprKind::Unary(_, inner)
        | ExprKind::Parenthesized(inner)
        | ExprKind::After(inner)
        | ExprKind::Member(inner, _)
        | ExprKind::Position(inner, _) => expression(inner, output),
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            expression(left, output);
            expression(right, output);
        }
        ExprKind::Call(callee, arguments) => {
            expression(callee, output);
            for argument in arguments {
                expression(argument, output);
            }
        }
        ExprKind::Tuple(values) => {
            for value in values {
                expression(value, output);
            }
        }
        ExprKind::Record { copy, fields, .. } => {
            if let Some(copy) = copy {
                expression(copy, output);
            }
            for (_, value, _) in fields {
                expression(value, output);
            }
        }
        ExprKind::Slice(value, start, stop) => {
            expression(value, output);
            if let Some(start) = start {
                expression(start, output);
            }
            if let Some(stop) = stop {
                expression(stop, output);
            }
        }
        ExprKind::MapLiteral { spread, entries } => {
            if let Some(spread) = spread {
                expression(spread, output);
            }
            for (key, value) in entries {
                expression(key, output);
                expression(value, output);
            }
        }
        ExprKind::Map {
            binders: values,
            value,
        }
        | ExprKind::SetFilter {
            binders: values,
            predicate: value,
        }
        | ExprKind::ListFilter {
            binders: values,
            predicate: value,
        } => {
            binders(values, output);
            block(value, output);
        }
        ExprKind::SetMap {
            binders: values,
            value,
            predicate,
        }
        | ExprKind::ListMap {
            binders: values,
            value,
            predicate,
        } => {
            binders(values, output);
            expression(value, output);
            if let Some(predicate) = predicate {
                block(predicate, output);
            }
        }
        ExprKind::Quant { domain, value, .. } => {
            expression(domain, output);
            block(value, output);
        }
        ExprKind::Lambda(_, _, value) | ExprKind::Temporal(_, value) => block(value, output),
        ExprKind::Case(value, arms) => {
            expression(value, output);
            for (_, arm) in arms {
                block(arm, output);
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

fn statements(body: &[Stmt], output: &mut impl FnMut(&Expr)) {
    for statement in body {
        match &statement.kind {
            StmtKind::Require(value) | StmtKind::Let(_, value) | StmtKind::Invoke(value) => {
                expression(value, output)
            }
            StmtKind::Assert { condition, .. } => block(condition, output),
            StmtKind::Next(next) => {
                for update in &next.updates {
                    expression(&update.target, output);
                    expression(&update.value, output);
                }
                for fragment in &next.fragments {
                    expression(fragment, output);
                }
            }
            StmtKind::Init(update) | StmtKind::Write(update) => {
                expression(&update.target, output);
                expression(&update.value, output);
            }
            StmtKind::Choose { binder, body } => {
                if let Some((_, _, domain, _)) = binder {
                    expression(domain, output);
                }
                statements(body, output);
            }
            StmtKind::Inline(body) => statements(body, output),
        }
    }
}

pub(super) fn declaration(declaration: &Decl, output: &mut impl FnMut(&Expr)) {
    match &declaration.kind {
        DeclKind::Const(value, _) | DeclKind::Derived(value) => expression(value, output),
        DeclKind::State {
            domain: Some(value),
            ..
        } => expression(value, output),
        DeclKind::Init(body)
        | DeclKind::Action(_, body)
        | DeclKind::Update(_, body)
        | DeclKind::Branch(_, body)
        | DeclKind::Step(body) => statements(body, output),
        DeclKind::Fn(function) => {
            if let Some(value) = &function.requires {
                expression(value, output);
            }
            if let Some(value) = &function.decreases {
                expression(value, output);
            }
            block(&function.body, output);
        }
        DeclKind::Property(_, value) | DeclKind::Assume(value) => block(value, output),
        DeclKind::Spec { body, fairness, .. } => {
            if let Some(body) = body {
                block(body, output);
            }
            for clause in fairness {
                expression(&clause.target, output);
            }
        }
        DeclKind::Scenario { values, .. } => {
            for (_, value) in values {
                expression(value, output);
            }
        }
        DeclKind::Enum(_)
        | DeclKind::Record { .. }
        | DeclKind::Message(_)
        | DeclKind::Param(_)
        | DeclKind::State { domain: None, .. } => {}
    }
}
