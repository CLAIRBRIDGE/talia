use super::*;

pub(crate) fn visit_declaration(declaration: &Decl, visit: &mut impl FnMut(&Expr)) {
    match &declaration.kind {
        DeclKind::Const(value, _) | DeclKind::Derived(value) => visit_expr(value, visit),
        DeclKind::State { domain, .. } => {
            if let Some(domain) = domain {
                visit_expr(domain, visit);
            }
        }
        DeclKind::Fn(function) => {
            if let Some(value) = &function.requires {
                visit_expr(value, visit);
            }
            if let Some(value) = &function.decreases {
                visit_expr(value, visit);
            }
            visit_block(&function.body, visit);
        }
        DeclKind::Action(_, body)
        | DeclKind::Update(_, body)
        | DeclKind::Branch(_, body)
        | DeclKind::Init(body)
        | DeclKind::Step(body) => visit_statements(body, visit),
        DeclKind::Property(_, block) | DeclKind::Assume(block) => visit_block(block, visit),
        DeclKind::Spec {
            fairness,
            action_constraints,
            ..
        } => {
            for clause in fairness {
                visit_expr(&clause.target, visit);
            }
            for clause in action_constraints {
                visit_expr(&clause.value, visit);
            }
        }
        DeclKind::Scenario { values, .. } => {
            for (_, value) in values {
                visit_expr(value, visit);
            }
        }
        DeclKind::Enum(_) | DeclKind::Record { .. } | DeclKind::Message(_) | DeclKind::Param(_) => {
        }
    }
}

pub(crate) fn visit_statements(statements: &[Stmt], visit: &mut impl FnMut(&Expr)) {
    for statement in statements {
        match &statement.kind {
            StmtKind::Require(value) | StmtKind::Let(_, value) | StmtKind::Invoke(value) => {
                visit_expr(value, visit)
            }
            StmtKind::Assert { condition, .. } => visit_block(condition, visit),
            StmtKind::Next(next) => {
                for update in &next.updates {
                    visit_expr(&update.target, visit);
                    visit_expr(&update.value, visit);
                    if let Some(guard) = &update.guard {
                        visit_expr(guard, visit);
                    }
                }
                for fragment in &next.fragments {
                    visit_expr(fragment, visit);
                }
            }
            StmtKind::Init(update) | StmtKind::Write(update) => {
                visit_expr(&update.target, visit);
                visit_expr(&update.value, visit);
                if let Some(guard) = &update.guard {
                    visit_expr(guard, visit);
                }
            }
            StmtKind::Choose { binder, body } => {
                if let Some((_, pattern, domain, _)) = binder {
                    visit_expr(domain, visit);
                    if let Some(pattern) = pattern {
                        visit_pattern(pattern, &domain.span, visit);
                    }
                }
                visit_statements(body, visit);
            }
            StmtKind::Inline(body) => visit_statements(body, visit),
        }
    }
}

pub(super) fn visit_block(block: &Block, visit: &mut impl FnMut(&Expr)) {
    for (_, value) in &block.bindings {
        visit_expr(value, visit);
    }
    visit_expr(&block.value, visit);
}

pub(crate) fn visit_expr(expression: &Expr, visit: &mut impl FnMut(&Expr)) {
    visit(expression);
    match &expression.kind {
        ExprKind::After(value)
        | ExprKind::Parenthesized(value)
        | ExprKind::Unary(_, value)
        | ExprKind::Member(value, _)
        | ExprKind::Position(value, _) => visit_expr(value, visit),
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            visit_expr(left, visit);
            visit_expr(right, visit);
        }
        ExprKind::Call(callee, arguments) => {
            visit_expr(callee, visit);
            for argument in arguments {
                visit_expr(argument, visit);
            }
        }
        ExprKind::Tuple(values) => {
            for value in values {
                visit_expr(value, visit);
            }
        }
        ExprKind::Record { copy, fields, .. } => {
            if let Some(copy) = copy {
                visit_expr(copy, visit);
            }
            for (_, value, _) in fields {
                visit_expr(value, visit);
            }
        }
        ExprKind::Slice(value, low, high) => {
            visit_expr(value, visit);
            if let Some(value) = low {
                visit_expr(value, visit);
            }
            if let Some(value) = high {
                visit_expr(value, visit);
            }
        }
        ExprKind::MapLiteral { spread, entries } => {
            if let Some(spread) = spread {
                visit_expr(spread, visit);
            }
            for (key, value) in entries {
                visit_expr(key, visit);
                visit_expr(value, visit);
            }
        }
        ExprKind::Map { binders, value } => {
            visit_binders(binders, visit);
            visit_block(value, visit);
        }
        ExprKind::SetFilter { binders, predicate }
        | ExprKind::ListFilter { binders, predicate } => {
            visit_binders(binders, visit);
            visit_block(predicate, visit);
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
            visit_binders(binders, visit);
            visit_expr(value, visit);
            if let Some(predicate) = predicate {
                visit_block(predicate, visit);
            }
        }
        ExprKind::Quant { domain, value, .. } => {
            visit_expr(domain, visit);
            visit_block(value, visit);
        }
        ExprKind::Lambda(_, _, body) | ExprKind::Temporal(_, body) => visit_block(body, visit),
        ExprKind::Case(value, arms) => {
            visit_expr(value, visit);
            for (pattern, arm) in arms {
                visit_pattern(pattern, &expression.span, visit);
                visit_block(arm, visit);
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

pub(super) fn visit_pattern(pattern: &Pattern, span: &Span, visit: &mut impl FnMut(&Expr)) {
    match pattern {
        Pattern::Name(name) | Pattern::Constructor { name, .. } => visit(&Expr {
            kind: ExprKind::Name(name.clone()),
            span: span.clone(),
        }),
        Pattern::Tuple(values) => {
            for value in values {
                visit_pattern(value, span, visit);
            }
        }
    }
}

pub(super) fn visit_binders(binders: &[Binder], visit: &mut impl FnMut(&Expr)) {
    for Binder { domain, .. } in binders {
        visit_expr(domain, visit);
    }
}
