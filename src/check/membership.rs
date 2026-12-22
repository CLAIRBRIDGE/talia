use super::*;

pub(crate) fn canonicalize_negated_memberships(
    declarations: &mut [Decl],
) -> Vec<NegatedMembershipRewrite> {
    fn block(block: &mut Block, output: &mut Vec<NegatedMembershipRewrite>) {
        for (_, value) in &mut block.bindings {
            expression(value, output);
        }
        expression(&mut block.value, output);
    }

    fn binders(binders: &mut [Binder], output: &mut Vec<NegatedMembershipRewrite>) {
        for binder in binders {
            expression(&mut binder.domain, output);
        }
    }

    fn expression(value: &mut Expr, output: &mut Vec<NegatedMembershipRewrite>) {
        crate::stack::maybe_grow(|| expression_inner(value, output))
    }

    fn expression_inner(value: &mut Expr, output: &mut Vec<NegatedMembershipRewrite>) {
        let rewrite = match &value.kind {
            ExprKind::Unary(operator, inner) if operator == "!" => match &inner.kind {
                ExprKind::Parenthesized(inner) => match &inner.kind {
                    ExprKind::Binary(membership, left, right) if membership == "in" => Some((
                        left.as_ref().clone(),
                        right.as_ref().clone(),
                        format!("{} notin {}", render(left), render(right)),
                    )),
                    _ => None,
                },
                ExprKind::Binary(membership, left, right) if membership == "in" => Some((
                    left.as_ref().clone(),
                    right.as_ref().clone(),
                    format!("{} notin {}", render(left), render(right)),
                )),
                _ => None,
            },
            _ => None,
        };
        if let Some((left, right, canonical)) = rewrite {
            output.push(NegatedMembershipRewrite {
                span: value.span.clone(),
                canonical,
            });
            value.kind = ExprKind::Binary("notin".into(), Box::new(left), Box::new(right));
        }
        match &mut value.kind {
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

    fn statements(body: &mut [Stmt], output: &mut Vec<NegatedMembershipRewrite>) {
        for statement in body {
            match &mut statement.kind {
                StmtKind::Require(value) | StmtKind::Let(_, value) | StmtKind::Invoke(value) => {
                    expression(value, output)
                }
                StmtKind::Assert { condition, .. } => block(condition, output),
                StmtKind::Next(next) => {
                    for update in &mut next.updates {
                        expression(&mut update.target, output);
                        expression(&mut update.value, output);
                    }
                    for fragment in &mut next.fragments {
                        expression(fragment, output);
                    }
                }
                StmtKind::Init(update) | StmtKind::Write(update) => {
                    expression(&mut update.target, output);
                    expression(&mut update.value, output);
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

    let mut output = Vec::new();
    for declaration in declarations {
        match &mut declaration.kind {
            DeclKind::Const(value, _) | DeclKind::Derived(value) => expression(value, &mut output),
            DeclKind::State {
                domain: Some(value),
                ..
            } => expression(value, &mut output),
            DeclKind::Init(body)
            | DeclKind::Action(_, body)
            | DeclKind::Update(_, body)
            | DeclKind::Branch(_, body)
            | DeclKind::Step(body) => statements(body, &mut output),
            DeclKind::Fn(function) => {
                if let Some(value) = &mut function.requires {
                    expression(value, &mut output);
                }
                if let Some(value) = &mut function.decreases {
                    expression(value, &mut output);
                }
                block(&mut function.body, &mut output);
            }
            DeclKind::Property(_, value) | DeclKind::Assume(value) => block(value, &mut output),
            DeclKind::Spec { body, fairness, .. } => {
                if let Some(body) = body {
                    block(body, &mut output);
                }
                for clause in fairness {
                    expression(&mut clause.target, &mut output);
                }
            }
            DeclKind::Scenario { values, .. } => {
                for (_, value) in values {
                    expression(value, &mut output);
                }
            }
            DeclKind::Enum(_)
            | DeclKind::Record { .. }
            | DeclKind::Message(_)
            | DeclKind::Param(_)
            | DeclKind::State { domain: None, .. } => {}
        }
    }
    output
}

fn render(value: &Expr) -> String {
    fn child(value: &Expr) -> String {
        let rendered = render(value);
        if matches!(value.kind, ExprKind::Binary(..)) {
            format!("({rendered})")
        } else {
            rendered
        }
    }
    match &value.kind {
        ExprKind::Int(value) => value.clone(),
        ExprKind::Bool(value) => if *value { "True" } else { "False" }.into(),
        ExprKind::String(value) => format!("{value:?}"),
        ExprKind::Name(value) => value.clone(),
        ExprKind::Prime(value) => format!("{value}'"),
        ExprKind::Parenthesized(value) => render(value),
        ExprKind::After(value) => format!("{}'", child(value)),
        ExprKind::Unary(operator, value) => format!("{operator}{}", child(value)),
        ExprKind::Binary(operator, left, right) => {
            format!("{} {operator} {}", child(left), child(right))
        }
        ExprKind::Call(callee, arguments) => format!(
            "{}({})",
            render(callee),
            arguments.iter().map(render).collect::<Vec<_>>().join(", ")
        ),
        ExprKind::Tuple(values) => format!(
            "({})",
            values.iter().map(render).collect::<Vec<_>>().join(", ")
        ),
        ExprKind::Member(value, field) => format!("{}.{field}", render(value)),
        ExprKind::Position(value, position) => format!("{}.{position}", render(value)),
        ExprKind::Index(value, index) => format!("{}[{}]", render(value), render(index)),
        ExprKind::Slice(value, start, stop) => format!(
            "{}[{}:{}]",
            render(value),
            start.as_deref().map(render).unwrap_or_default(),
            stop.as_deref().map(render).unwrap_or_default()
        ),
        _ => expression_key(value),
    }
}

pub(super) fn negated_membership_rewrites(declarations: &[Decl]) -> Vec<NegatedMembershipRewrite> {
    let mut output = Vec::new();
    for declaration in declarations {
        membership_visit::declaration(declaration, &mut |value| {
            let ExprKind::Unary(operator, inner) = &value.kind else {
                return;
            };
            if operator != "!" {
                return;
            }
            let inner = match &inner.kind {
                ExprKind::Parenthesized(value) => value,
                _ => inner,
            };
            if let ExprKind::Binary(membership, left, right) = &inner.kind
                && membership == "in"
            {
                output.push(NegatedMembershipRewrite {
                    span: value.span.clone(),
                    canonical: format!("{} notin {}", render(left), render(right)),
                });
            }
        });
    }
    output
}
mod membership_visit;
