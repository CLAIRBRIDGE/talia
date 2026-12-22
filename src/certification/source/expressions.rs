use super::*;

pub(super) fn call_name(expression: &Expr) -> Option<String> {
    match &expression.unparenthesized().kind {
        ExprKind::Name(name) => Some(name.clone()),
        ExprKind::Member(root, member) => Some(format!("{}.{}", call_name(root)?, member)),
        _ => None,
    }
}

pub(super) fn type_name(syntax: &TypeSyntax) -> String {
    if syntax.name == "$Tuple" {
        return format!(
            "({})",
            syntax
                .args
                .iter()
                .map(type_name)
                .collect::<Vec<_>>()
                .join(", ")
        );
    }
    if syntax.name == "fn" {
        let (result, arguments) = syntax.args.split_last().expect("parsed function type");
        return format!(
            "fn({}) -> {}",
            arguments
                .iter()
                .map(type_name)
                .collect::<Vec<_>>()
                .join(", "),
            type_name(result)
        );
    }
    if syntax.args.is_empty() {
        syntax.name.clone()
    } else {
        format!(
            "{}({})",
            syntax.name,
            syntax
                .args
                .iter()
                .map(type_name)
                .collect::<Vec<_>>()
                .join(", ")
        )
    }
}

pub(super) fn expression_issues(expression: &Expr, issues: &mut Vec<CoverageIssue>) {
    match &expression.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Name(_) | ExprKind::Prime(_) => {}
        ExprKind::Parenthesized(value) => expression_issues(value, issues),
        ExprKind::After(value) => {
            issue(issues, &expression.span, "step invariant");
            expression_issues(value, issues);
        }
        ExprKind::String(_) => issue(issues, &expression.span, "string value"),
        ExprKind::Unreachable(_) => issue(issues, &expression.span, "unreachable expression"),
        ExprKind::Unary(operator, inner) => {
            issue(
                issues,
                &expression.span,
                format!("unary `{operator}` expression"),
            );
            expression_issues(inner, issues);
        }
        ExprKind::Binary(operator, left, right) => {
            issue(
                issues,
                &expression.span,
                format!("binary `{operator}` expression"),
            );
            expression_issues(left, issues);
            expression_issues(right, issues);
        }
        ExprKind::Call(callee, arguments) => {
            let resolved = call_name(callee);
            if resolved.as_deref() == Some("$enabled") {
                issue(issues, &expression.span, "enabled predicate");
                return;
            }
            let name = resolved
                .clone()
                .unwrap_or_else(|| "computed function".into());
            let construct = if name.starts_with("set.") {
                format!("set-library call `{name}`")
            } else if name.starts_with("map.") {
                format!("map-library call `{name}`")
            } else if name.starts_with("list.") {
                format!("list-library call `{name}`")
            } else {
                format!("function call `{name}`")
            };
            issue(issues, &expression.span, construct);
            if resolved.is_none() {
                expression_issues(callee, issues);
            }
            for argument in arguments {
                expression_issues(argument, issues);
            }
        }
        ExprKind::Tuple(values) => {
            issue(issues, &expression.span, "tuple literal");
            for value in values {
                expression_issues(value, issues);
            }
        }
        ExprKind::Record { copy, fields, .. } => {
            issue(issues, &expression.span, "record value");
            if let Some(copy) = copy {
                expression_issues(copy, issues);
            }
            for (_, value, _) in fields {
                expression_issues(value, issues);
            }
        }
        ExprKind::Member(value, _) => {
            issue(issues, &expression.span, "record member access");
            expression_issues(value, issues);
        }
        ExprKind::Position(value, _) => {
            issue(issues, &expression.span, "tuple position access");
            expression_issues(value, issues);
        }
        ExprKind::Index(value, key) => {
            issue(issues, &expression.span, "indexed access");
            expression_issues(value, issues);
            expression_issues(key, issues);
        }
        ExprKind::Slice(value, start, stop) => {
            issue(issues, &expression.span, "list slice");
            expression_issues(value, issues);
            for bound in [start.as_deref(), stop.as_deref()].into_iter().flatten() {
                expression_issues(bound, issues);
            }
        }
        ExprKind::MapLiteral { spread, entries } => {
            issue(issues, &expression.span, "map literal");
            if let Some(spread) = spread {
                expression_issues(spread, issues);
            }
            for (key, value) in entries {
                expression_issues(key, issues);
                expression_issues(value, issues);
            }
        }
        ExprKind::Map { binders, value } => {
            issue(issues, &expression.span, "map comprehension");
            for binder in binders {
                expression_issues(&binder.domain, issues);
            }
            block_issues(value, issues);
        }
        ExprKind::SetFilter { binders, predicate } => {
            issue(issues, &expression.span, "set filter");
            for binder in binders {
                expression_issues(&binder.domain, issues);
            }
            block_issues(predicate, issues);
        }
        ExprKind::ListFilter { binders, predicate } => {
            issue(issues, &expression.span, "list filter");
            for binder in binders {
                expression_issues(&binder.domain, issues);
            }
            block_issues(predicate, issues);
        }
        ExprKind::SetMap {
            binders,
            value,
            predicate,
        } => {
            issue(issues, &expression.span, "set map");
            for binder in binders {
                expression_issues(&binder.domain, issues);
            }
            if let Some(predicate) = predicate {
                block_issues(predicate, issues);
            }
            expression_issues(value, issues);
        }
        ExprKind::ListMap {
            binders,
            value,
            predicate,
        } => {
            issue(issues, &expression.span, "list map");
            for binder in binders {
                expression_issues(&binder.domain, issues);
            }
            if let Some(predicate) = predicate {
                block_issues(predicate, issues);
            }
            expression_issues(value, issues);
        }
        ExprKind::Quant { domain, value, .. } => {
            issue(issues, &expression.span, "quantified expression");
            expression_issues(domain, issues);
            block_issues(value, issues);
        }
        ExprKind::Lambda(_, _, body) => {
            issue(issues, &expression.span, "callback expression");
            block_issues(body, issues);
        }
        ExprKind::Case(value, arms) => {
            issue(issues, &expression.span, "case expression");
            expression_issues(value, issues);
            for (_, body) in arms {
                block_issues(body, issues);
            }
        }
        ExprKind::Temporal(operator, body) => {
            issue(
                issues,
                &expression.span,
                format!("temporal `{operator}` expression"),
            );
            block_issues(body, issues);
        }
    }
}

pub(super) fn block_issues(block: &Block, issues: &mut Vec<CoverageIssue>) {
    for (_, value) in &block.bindings {
        issue(issues, &value.span, "local expression binding");
        expression_issues(value, issues);
    }
    expression_issues(&block.value, issues);
}

pub(super) fn scalar_literal(expression: &Expr) -> bool {
    let expression = expression.unparenthesized();
    matches!(expression.kind, ExprKind::Int(_) | ExprKind::Bool(_))
        || matches!(&expression.kind, ExprKind::Unary(operator, inner)
            if operator == "-" && matches!(inner.unparenthesized().kind, ExprKind::Int(_)))
}

pub(super) fn value_issues(expression: &Expr, role: &str, issues: &mut Vec<CoverageIssue>) {
    if scalar_literal(expression) {
        return;
    }
    if matches!(expression.unparenthesized().kind, ExprKind::Name(_)) {
        issue(issues, &expression.span, role);
    } else {
        expression_issues(expression, issues);
    }
}
