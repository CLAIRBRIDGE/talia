use super::*;

pub fn update_root(update: &Update) -> Option<&str> {
    let mut root = &update.target;
    while let ExprKind::Index(source, _) = &root.kind {
        root = source;
    }
    match &root.kind {
        ExprKind::Name(name) => Some(name),
        _ => None,
    }
}

pub fn stage_writes<'a>(body: &'a [Stmt], state: &str, output: &mut Vec<&'a Update>) {
    for statement in body {
        match &statement.kind {
            StmtKind::Next(next) => output.extend(
                next.updates
                    .iter()
                    .filter(|update| update_root(update) == Some(state)),
            ),
            StmtKind::Write(update) | StmtKind::Init(update) => {
                if update_root(update) == Some(state) {
                    output.push(update);
                }
            }
            StmtKind::Inline(body) | StmtKind::Choose { body, .. } => {
                stage_writes(body, state, output)
            }
            _ => {}
        }
    }
}

pub fn reads_own_stage(expression: &Expr, state: &str, parameter: &str) -> bool {
    let ExprKind::Index(root, key) = &expression.unparenthesized().kind else {
        return false;
    };
    matches!(&root.kind, ExprKind::Name(name) if name == state)
        && matches!(&key.unparenthesized().kind, ExprKind::Name(name) if name == parameter)
}

pub fn writes_own_stage(update: &Update, state: &str, parameter: &str) -> bool {
    update.primed && reads_own_stage(&update.target, state, parameter)
}

pub fn value_leaves<'a>(value: &'a Expr, output: &mut Vec<&'a Expr>) {
    match &value.unparenthesized().kind {
        ExprKind::Case(_, arms) => {
            for (_, arm) in arms {
                value_leaves(&arm.value, output);
            }
        }
        _ => output.push(value.unparenthesized()),
    }
}

pub fn init_writes<'a>(body: &'a [Stmt], state: &str) -> Vec<&'a Update> {
    let mut output = Vec::new();
    stage_writes(body, state, &mut output);
    output
}

pub fn literal_stages(value: &Expr, process: &Process, output: &mut BTreeSet<String>) -> bool {
    match &value.unparenthesized().kind {
        ExprKind::Map { value, .. } => literal_stages(&value.value, process, output),
        ExprKind::MapLiteral {
            spread: None,
            entries,
        } => entries
            .iter()
            .all(|(_, value)| literal_stages(value, process, output)),
        _ => {
            let mut leaves = Vec::new();
            value_leaves(value, &mut leaves);
            leaves.into_iter().all(|leaf| match &leaf.kind {
                ExprKind::Name(stage) if process.is_stage(stage) => {
                    output.insert(stage.clone());
                    true
                }
                _ => false,
            })
        }
    }
}

pub fn complete_guard(guard: &Expr) -> bool {
    let ExprKind::Binary(operator, yes, no) = &guard.kind else {
        return false;
    };
    operator == "||"
        && branch_guards(yes)
            .into_iter()
            .any(|(condition, yes_inner)| {
                let negation = crate::check::expression_key(&negated(condition));
                branch_guards(no).into_iter().any(|(other, no_inner)| {
                    crate::check::expression_key(other) == negation
                        && yes_inner.is_none_or(complete_guard)
                        && no_inner.is_none_or(complete_guard)
                })
            })
}

fn branch_guards(guard: &Expr) -> Vec<(&Expr, Option<&Expr>)> {
    let mut output = vec![(guard, None)];
    if let ExprKind::Binary(operator, condition, inner) = &guard.kind
        && operator == "&&"
    {
        output.push((condition.as_ref(), Some(inner.as_ref())));
    }
    output
}

fn negated(condition: &Expr) -> Expr {
    let membership = match &condition.kind {
        ExprKind::Parenthesized(inner) => inner.as_ref(),
        _ => condition,
    };
    let kind = match &membership.kind {
        ExprKind::Binary(operator, left, right) if operator == "in" => {
            ExprKind::Binary("notin".into(), left.clone(), right.clone())
        }
        _ => ExprKind::Unary("!".into(), Box::new(condition.clone())),
    };
    Expr {
        kind,
        span: condition.span.clone(),
    }
}
