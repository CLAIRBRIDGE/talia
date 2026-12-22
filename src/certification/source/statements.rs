use super::*;

pub(super) fn update_issues(
    update: &Update,
    initial: bool,
    state_names: &std::collections::BTreeSet<String>,
    issues: &mut Vec<CoverageIssue>,
) {
    if update.uniform {
        issue(issues, &update.span, "uniform map initialization");
    }
    match &update.target.unparenthesized().kind {
        ExprKind::Name(name) if state_names.contains(name) => {}
        ExprKind::Index(_, _) => issue(issues, &update.span, "indexed state update"),
        _ => issue(issues, &update.span, "non-scalar state update target"),
    }
    if initial {
        value_issues(&update.value, "non-literal initializer", issues);
    } else if let ExprKind::Name(name) = &update.value.unparenthesized().kind {
        if !state_names.contains(name) {
            issue(
                issues,
                &update.value.span,
                format!("read of non-state value `{name}`"),
            );
        }
    } else {
        value_issues(&update.value, "non-literal/non-state update value", issues);
    }
}

pub(super) fn next_issues(
    next: &Next,
    state_names: &std::collections::BTreeSet<String>,
    issues: &mut Vec<CoverageIssue>,
) {
    for update in &next.updates {
        update_issues(update, false, state_names, issues);
    }
    for fragment in &next.fragments {
        let name = match &fragment.unparenthesized().kind {
            ExprKind::Call(callee, arguments) => {
                for argument in arguments {
                    expression_issues(argument, issues);
                }
                call_name(callee).unwrap_or_else(|| "<computed>".into())
            }
            _ => "<computed>".into(),
        };
        issue(
            issues,
            &fragment.span,
            format!("update-fragment application `{name}`"),
        );
    }
}

pub(super) fn statement_issues(
    statement: &Stmt,
    state_names: &std::collections::BTreeSet<String>,
    initial: bool,
    direct_next: bool,
    issues: &mut Vec<CoverageIssue>,
) {
    match &statement.kind {
        StmtKind::Init(update) | StmtKind::Write(update) => {
            update_issues(update, initial, state_names, issues)
        }
        StmtKind::Next(next) => {
            if !direct_next {
                issue(issues, &statement.span, "non-direct `next` statement");
            }
            next_issues(next, state_names, issues);
        }
        StmtKind::Require(expression) => {
            issue(issues, &statement.span, "guard statement");
            expression_issues(expression, issues);
        }
        StmtKind::Assert { condition, .. } => {
            issue(issues, &statement.span, "assert statement");
            block_issues(condition, issues);
        }
        StmtKind::Let(_, expression) => {
            issue(issues, &statement.span, "local action binding");
            expression_issues(expression, issues);
        }
        StmtKind::Choose { binder, body } => {
            issue(issues, &statement.span, "choice statement");
            if let Some((_, _, domain, _)) = binder {
                expression_issues(domain, issues);
            }
            for child in body {
                statement_issues(child, state_names, initial, false, issues);
            }
        }
        StmtKind::Inline(body) => {
            issue(issues, &statement.span, "inline action");
            for child in body {
                statement_issues(child, state_names, initial, false, issues);
            }
        }
        StmtKind::Invoke(expression) => {
            let name = match &expression.unparenthesized().kind {
                ExprKind::Call(callee, arguments) => {
                    for argument in arguments {
                        expression_issues(argument, issues);
                    }
                    call_name(callee)
                }
                _ => call_name(expression),
            }
            .unwrap_or_else(|| "<computed>".into());
            issue(
                issues,
                &statement.span,
                format!("named action invocation `{name}`"),
            );
        }
    }
}
