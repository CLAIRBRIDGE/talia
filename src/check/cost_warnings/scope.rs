use super::*;

pub(super) fn declaration(
    declaration: &Decl,
    bound: &mut Bound<'_>,
    visit: &mut impl FnMut(&mut Bound<'_>, &Expr),
) {
    let checkpoint = bound.saved.len();
    let parameters = match &declaration.kind {
        DeclKind::Fn(function) => function.parameters.as_slice(),
        DeclKind::Action(parameters, _)
        | DeclKind::Update(parameters, _)
        | DeclKind::Branch(parameters, _) => parameters.as_slice(),
        _ => &[],
    };
    parameters_scope(parameters, bound);
    match &declaration.kind {
        DeclKind::Const(value, _) | DeclKind::Derived(value) => visit_expr(value, bound, visit),
        DeclKind::State { domain, .. } => {
            if let Some(domain) = domain {
                visit_expr(domain, bound, visit);
            }
        }
        DeclKind::Fn(function) => {
            if let Some(value) = &function.requires {
                visit_expr(value, bound, visit);
            }
            if let Some(value) = &function.decreases {
                visit_expr(value, bound, visit);
            }
            visit_block(&function.body, bound, visit);
        }
        DeclKind::Action(_, body)
        | DeclKind::Update(_, body)
        | DeclKind::Branch(_, body)
        | DeclKind::Init(body)
        | DeclKind::Step(body) => visit_statements(body, bound, visit),
        DeclKind::Property(_, block) | DeclKind::Assume(block) => visit_block(block, bound, visit),
        DeclKind::Spec {
            fairness,
            action_constraints,
            ..
        } => {
            for clause in fairness {
                visit_expr(&clause.target, bound, visit);
            }
            for clause in action_constraints {
                visit_expr(&clause.value, bound, visit);
            }
        }
        DeclKind::Scenario { values, .. } => {
            for (_, value) in values {
                visit_expr(value, bound, visit);
            }
        }
        DeclKind::Enum(_) | DeclKind::Record { .. } | DeclKind::Message(_) | DeclKind::Param(_) => {
        }
    }
    bound.restore(checkpoint);
}

pub(super) fn visit_statements(
    statements: &[Stmt],
    bound: &mut Bound<'_>,
    visit: &mut impl FnMut(&mut Bound<'_>, &Expr),
) {
    let checkpoint = bound.saved.len();
    for statement in statements {
        match &statement.kind {
            StmtKind::Require(value) | StmtKind::Invoke(value) => visit_expr(value, bound, visit),
            StmtKind::Let(name, value) => {
                visit_expr(value, bound, visit);
                let local = bound.local(value);
                bound.bind(name, local);
            }
            StmtKind::Assert { condition, .. } => visit_block(condition, bound, visit),
            StmtKind::Next(next) => {
                for update in &next.updates {
                    visit_expr(&update.target, bound, visit);
                    visit_expr(&update.value, bound, visit);
                    if let Some(guard) = &update.guard {
                        visit_expr(guard, bound, visit);
                    }
                }
                for fragment in &next.fragments {
                    visit_expr(fragment, bound, visit);
                }
            }
            StmtKind::Init(update) | StmtKind::Write(update) => {
                visit_expr(&update.target, bound, visit);
                visit_expr(&update.value, bound, visit);
                if let Some(guard) = &update.guard {
                    visit_expr(guard, bound, visit);
                }
            }
            StmtKind::Choose { binder, body } => {
                let checkpoint = bound.saved.len();
                if let Some((name, pattern, domain, _)) = binder {
                    visit_expr(domain, bound, visit);
                    bound.bind(name, Local::default());
                    if let Some(pattern) = pattern {
                        bind_pattern(pattern, bound);
                        visit_pattern(pattern, &domain.span, bound, visit);
                    }
                }
                visit_statements(body, bound, visit);
                bound.restore(checkpoint);
            }
            StmtKind::Inline(body) => visit_statements(body, bound, visit),
        }
    }
    bound.restore(checkpoint);
}

pub(super) fn visit_block(
    block: &Block,
    bound: &mut Bound<'_>,
    visit: &mut impl FnMut(&mut Bound<'_>, &Expr),
) {
    let checkpoint = bound.saved.len();
    for (name, value) in &block.bindings {
        visit_expr(value, bound, visit);
        let local = bound.local(value);
        bound.bind(name, local);
    }
    visit_expr(&block.value, bound, visit);
    bound.restore(checkpoint);
}

pub(crate) fn visit_expr(
    expression: &Expr,
    bound: &mut Bound<'_>,
    visit: &mut impl FnMut(&mut Bound<'_>, &Expr),
) {
    crate::stack::maybe_grow(|| visit_expr_inner(expression, bound, visit));
}

fn visit_expr_inner(
    expression: &Expr,
    bound: &mut Bound<'_>,
    visit: &mut impl FnMut(&mut Bound<'_>, &Expr),
) {
    visit(bound, expression);
    let checkpoint = bound.saved.len();
    match &expression.kind {
        ExprKind::After(value)
        | ExprKind::Parenthesized(value)
        | ExprKind::Unary(_, value)
        | ExprKind::Member(value, _)
        | ExprKind::Position(value, _) => visit_expr(value, bound, visit),
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            visit_expr(left, bound, visit);
            visit_expr(right, bound, visit);
        }
        ExprKind::Call(callee, arguments) => {
            visit_expr(callee, bound, visit);
            for argument in arguments {
                visit_expr(argument, bound, visit);
            }
        }
        ExprKind::Tuple(values) => {
            for value in values {
                visit_expr(value, bound, visit);
            }
        }
        ExprKind::Record { copy, fields, .. } => {
            if let Some(copy) = copy {
                visit_expr(copy, bound, visit);
            }
            for (_, value, _) in fields {
                visit_expr(value, bound, visit);
            }
        }
        ExprKind::Slice(value, low, high) => {
            visit_expr(value, bound, visit);
            if let Some(value) = low {
                visit_expr(value, bound, visit);
            }
            if let Some(value) = high {
                visit_expr(value, bound, visit);
            }
        }
        ExprKind::MapLiteral { spread, entries } => {
            if let Some(spread) = spread {
                visit_expr(spread, bound, visit);
            }
            for (key, value) in entries {
                visit_expr(key, bound, visit);
                visit_expr(value, bound, visit);
            }
        }
        ExprKind::Map { binders, value } => {
            visit_binders(binders, bound, visit);
            visit_block(value, bound, visit);
        }
        ExprKind::SetFilter { binders, predicate }
        | ExprKind::ListFilter { binders, predicate } => {
            visit_binders(binders, bound, visit);
            visit_block(predicate, bound, visit);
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
            visit_binders(binders, bound, visit);
            visit_expr(value, bound, visit);
            if let Some(predicate) = predicate {
                visit_block(predicate, bound, visit);
            }
        }
        ExprKind::Quant {
            binder,
            pattern,
            domain,
            value,
            ..
        } => {
            visit_expr(domain, bound, visit);
            bound.bind(binder, Local::default());
            if let Some(pattern) = pattern {
                bind_pattern(pattern, bound);
            }
            visit_block(value, bound, visit);
        }
        ExprKind::Lambda(parameters, _, body) => {
            parameters_scope(parameters, bound);
            visit_block(body, bound, visit);
        }
        ExprKind::Temporal(_, body) => visit_block(body, bound, visit),
        ExprKind::Case(value, arms) => {
            visit_expr(value, bound, visit);
            for (pattern, arm) in arms {
                let checkpoint = bound.saved.len();
                visit_pattern(pattern, &expression.span, bound, visit);
                if !matches!(pattern, Pattern::Name(_)) {
                    bind_pattern(pattern, bound);
                }
                visit_block(arm, bound, visit);
                bound.restore(checkpoint);
            }
        }
        ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Unreachable(_)
        | ExprKind::Name(_)
        | ExprKind::Prime(_) => {}
    }
    bound.restore(checkpoint);
}

pub(super) fn visit_pattern(
    pattern: &Pattern,
    span: &Span,
    bound: &mut Bound<'_>,
    visit: &mut impl FnMut(&mut Bound<'_>, &Expr),
) {
    match pattern {
        Pattern::Name(name) | Pattern::Constructor { name, .. } => visit(
            bound,
            &Expr {
                kind: ExprKind::Name(name.clone()),
                span: span.clone(),
            },
        ),
        Pattern::Tuple(values) => {
            for value in values {
                visit_pattern(value, span, bound, visit);
            }
        }
    }
}

pub(super) fn visit_binders(
    binders: &[Binder],
    bound: &mut Bound<'_>,
    visit: &mut impl FnMut(&mut Bound<'_>, &Expr),
) {
    for Binder {
        name,
        domain,
        pattern,
        ..
    } in binders
    {
        visit_expr(domain, bound, visit);
        bound.bind(name, Local::default());
        if let Some(pattern) = pattern {
            bind_pattern(pattern, bound);
        }
    }
}

fn parameters_scope(parameters: &[Param], bound: &mut Bound<'_>) {
    for parameter in parameters {
        let set = parameter
            .annotation
            .as_ref()
            .and_then(|annotation| bound.annotation(annotation, &mut BTreeSet::new(), true));
        bound.bind(&parameter.name, Local { integer: None, set });
    }
}
fn bind_pattern(pattern: &Pattern, bound: &mut Bound<'_>) {
    match pattern {
        Pattern::Name(name) => bound.bind(name, Local::default()),
        Pattern::Tuple(patterns) => {
            for pattern in patterns {
                bind_pattern(pattern, bound);
            }
        }
        Pattern::Constructor { fields, .. } => {
            for field in fields {
                bound.bind(&field.binding, Local::default());
            }
        }
    }
}
