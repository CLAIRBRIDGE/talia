use super::*;

pub(super) fn plan_snake(name: &str, span: &Span, output: &mut Vec<(String, String, Span)>) {
    if name != "_" && !name.starts_with('$') && !snake_case(name) {
        output.push((name.into(), to_snake_case(name), span.clone()));
    }
}

pub(super) fn plan_pascal(name: &str, span: &Span, output: &mut Vec<(String, String, Span)>) {
    if !pascal_case(name) {
        output.push((name.into(), to_pascal_case(name), span.clone()));
    }
}

pub(super) fn collect_parameters(parameters: &[Param], output: &mut Vec<(String, String, Span)>) {
    for parameter in parameters {
        plan_snake(&parameter.name, &parameter.span, output);
    }
}

pub(super) fn collect_declaration(declaration: &Decl, output: &mut Vec<(String, String, Span)>) {
    match &declaration.kind {
        DeclKind::Const(value, _) | DeclKind::Derived(value) => collect_expression(value, output),
        DeclKind::State { domain, .. } => {
            if let Some(domain) = domain {
                collect_expression(domain, output);
            }
        }
        DeclKind::Fn(function) => {
            collect_parameters(&function.parameters, output);
            if let Some(value) = &function.requires {
                collect_expression(value, output);
            }
            if let Some(value) = &function.decreases {
                collect_expression(value, output);
            }
            collect_block(&function.body, output);
        }
        DeclKind::Action(parameters, body)
        | DeclKind::Update(parameters, body)
        | DeclKind::Branch(parameters, body) => {
            collect_parameters(parameters, output);
            collect_statements(body, output);
        }
        DeclKind::Init(body) | DeclKind::Step(body) => collect_statements(body, output),
        DeclKind::Property(_, block) | DeclKind::Assume(block) => collect_block(block, output),
        DeclKind::Spec { body, fairness, .. } => {
            if let Some(body) = body {
                collect_block(body, output);
            }
            for clause in fairness {
                collect_expression(&clause.target, output);
            }
        }
        DeclKind::Scenario { values, .. } => {
            for (_, value) in values {
                collect_expression(value, output);
            }
        }
        DeclKind::Enum(_) | DeclKind::Record { .. } | DeclKind::Message(_) | DeclKind::Param(_) => {
        }
    }
}

pub(super) fn collect_block(block: &Block, output: &mut Vec<(String, String, Span)>) {
    for (name, value) in &block.bindings {
        plan_snake(name, &block.span, output);
        collect_expression(value, output);
    }
    collect_expression(&block.value, output);
}

pub(super) fn collect_statements(statements: &[Stmt], output: &mut Vec<(String, String, Span)>) {
    for statement in statements {
        match &statement.kind {
            StmtKind::Require(value) | StmtKind::Invoke(value) => collect_expression(value, output),
            StmtKind::Assert {
                name,
                name_span,
                condition,
            } => {
                plan_snake(name, name_span, output);
                collect_block(condition, output);
            }
            StmtKind::Let(name, value) => {
                plan_snake(name, &statement.span, output);
                collect_expression(value, output);
            }
            StmtKind::Next(next) => {
                for update in &next.updates {
                    collect_expression(&update.target, output);
                    collect_expression(&update.value, output);
                }
                for fragment in &next.fragments {
                    collect_expression(fragment, output);
                }
            }
            StmtKind::Init(update) | StmtKind::Write(update) => {
                collect_expression(&update.target, output);
                collect_expression(&update.value, output);
            }
            StmtKind::Choose { binder, body } => {
                if let Some((name, pattern, domain, _)) = binder {
                    collect_binder(name, pattern.as_ref(), &statement.span, output);
                    collect_expression(domain, output);
                }
                collect_statements(body, output);
            }
            StmtKind::Inline(body) => collect_statements(body, output),
        }
    }
}

pub(super) fn collect_binder(
    name: &str,
    pattern: Option<&Pattern>,
    span: &Span,
    output: &mut Vec<(String, String, Span)>,
) {
    if let Some(pattern) = pattern {
        collect_pattern(pattern, span, output);
    } else {
        plan_snake(name, span, output);
    }
}

pub(super) fn collect_pattern(
    pattern: &Pattern,
    span: &Span,
    output: &mut Vec<(String, String, Span)>,
) {
    match pattern {
        Pattern::Name(name) if name == "_" => {}
        Pattern::Name(name)
            if name.starts_with(|character: char| character.is_ascii_uppercase()) =>
        {
            plan_pascal(name, span, output);
        }
        Pattern::Name(name) => plan_snake(name, span, output),
        Pattern::Tuple(values) => {
            for value in values {
                collect_pattern(value, span, output);
            }
        }
        Pattern::Constructor { name, fields, .. } => {
            plan_pascal(name, span, output);
            for field in fields {
                if field.binding != "_" {
                    plan_snake(&field.binding, &field.span, output);
                }
            }
        }
    }
}

pub(super) fn collect_expression(expression: &Expr, output: &mut Vec<(String, String, Span)>) {
    match &expression.kind {
        ExprKind::Unary(_, value) | ExprKind::Parenthesized(value) | ExprKind::After(value) => {
            collect_expression(value, output)
        }
        ExprKind::Temporal(_, block) => collect_block(block, output),
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            collect_expression(left, output);
            collect_expression(right, output);
        }
        ExprKind::Call(callee, arguments) => {
            collect_expression(callee, output);
            for argument in arguments {
                collect_expression(argument, output);
            }
        }
        ExprKind::Tuple(values) => {
            for value in values {
                collect_expression(value, output);
            }
        }
        ExprKind::Record { copy, fields, .. } => {
            if let Some(copy) = copy {
                collect_expression(copy, output);
            }
            for (_, value, _) in fields {
                collect_expression(value, output);
            }
        }
        ExprKind::Member(value, _) | ExprKind::Position(value, _) => {
            collect_expression(value, output)
        }
        ExprKind::Slice(value, start, end) => {
            collect_expression(value, output);
            if let Some(start) = start {
                collect_expression(start, output);
            }
            if let Some(end) = end {
                collect_expression(end, output);
            }
        }
        ExprKind::MapLiteral { spread, entries } => {
            if let Some(spread) = spread {
                collect_expression(spread, output);
            }
            for (key, value) in entries {
                collect_expression(key, output);
                collect_expression(value, output);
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
            collect_binders(binders, output);
            collect_block(value, output);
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
            collect_binders(binders, output);
            collect_expression(value, output);
            if let Some(predicate) = predicate {
                collect_block(predicate, output);
            }
        }
        ExprKind::Quant {
            binder,
            pattern,
            domain,
            value,
            ..
        } => {
            collect_binder(binder, pattern.as_ref(), &expression.span, output);
            collect_expression(domain, output);
            collect_block(value, output);
        }
        ExprKind::Lambda(parameters, _, body) => {
            collect_parameters(parameters, output);
            collect_block(body, output);
        }
        ExprKind::Case(value, arms) => {
            collect_expression(value, output);
            for (pattern, body) in arms {
                collect_pattern(pattern, &body.span, output);
                collect_block(body, output);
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

pub(super) fn collect_binders(
    binders: &[crate::ast::Binder],
    output: &mut Vec<(String, String, Span)>,
) {
    for binder in binders {
        collect_binder(
            &binder.name,
            binder.pattern.as_ref(),
            &binder.domain.span,
            output,
        );
        collect_expression(&binder.domain, output);
    }
}
