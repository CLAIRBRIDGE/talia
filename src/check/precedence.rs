use crate::ast::*;
use crate::structure::expression_text;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PrecedenceRewrite {
    pub span: Span,
    pub parenthesize: Vec<Span>,
    pub message: String,
}

fn binary_operator(value: &Expr) -> Option<&str> {
    match &value.kind {
        ExprKind::Binary(operator, _, _) => Some(operator.as_str()),
        _ => None,
    }
}

fn grouped(value: &Expr, group: bool) -> String {
    if group {
        format!("({})", expression_text(value))
    } else {
        expression_text(value)
    }
}

fn check_binary(value: &Expr, output: &mut Vec<PrecedenceRewrite>) -> Result<()> {
    let ExprKind::Binary(operator, left, right) = &value.kind else {
        return Ok(());
    };
    let left_operator = binary_operator(left);
    let right_operator = binary_operator(right);

    if operator != "??" && (left_operator == Some("??") || right_operator == Some("??")) {
        let written = format!(
            "{} {operator} {}",
            expression_text(left),
            expression_text(right)
        );
        let (first, second) = if left_operator == Some("??") {
            let ExprKind::Binary(_, option, fallback) = &left.kind else {
                unreachable!()
            };
            (
                format!(
                    "({}) {operator} {}",
                    expression_text(left),
                    expression_text(right)
                ),
                format!(
                    "{} ?? ({} {operator} {})",
                    expression_text(option),
                    expression_text(fallback),
                    expression_text(right)
                ),
            )
        } else {
            let ExprKind::Binary(_, option, fallback) = &right.kind else {
                unreachable!()
            };
            (
                format!(
                    "{} {operator} ({})",
                    expression_text(left),
                    expression_text(right)
                ),
                format!(
                    "({} {operator} {}) ?? {}",
                    expression_text(left),
                    expression_text(option),
                    expression_text(fallback)
                ),
            )
        };
        return Err(value
            .span
            .error(format!("{written} is ambiguous; write {first} or {second}")));
    }

    let (tighter, left_mixed, right_mixed) = match operator.as_str() {
        "||" => (
            "&&",
            left_operator == Some("&&"),
            right_operator == Some("&&"),
        ),
        "??" => {
            let Some(other) = left_operator
                .filter(|child| *child != "??")
                .or_else(|| right_operator.filter(|child| *child != "??"))
            else {
                return Ok(());
            };
            if !matches!(
                other,
                "+" | "-" | "*" | "//" | "%" | "union" | "intersect" | ".."
            ) {
                return Err(value.span.error(format!(
                    "internal error: {} ?? {} mixes ?? with an operator the grammar cannot place beside it",
                    expression_text(left),
                    expression_text(right)
                )));
            }
            (
                other,
                left_operator.is_some_and(|child| child != "??"),
                right_operator.is_some_and(|child| child != "??"),
            )
        }
        _ => return Ok(()),
    };
    if !left_mixed && !right_mixed {
        return Ok(());
    }
    let parenthesize = [(left_mixed, left), (right_mixed, right)]
        .into_iter()
        .filter(|(mixed, _)| *mixed)
        .map(|(_, operand)| operand.span.clone())
        .collect();
    let canonical = format!(
        "{} {operator} {}",
        grouped(left, left_mixed),
        grouped(right, right_mixed)
    );
    output.push(PrecedenceRewrite {
        span: value.span.clone(),
        parenthesize,
        message: format!("{tighter} binds tighter than {operator}; write {canonical}"),
    });
    Ok(())
}

pub(crate) fn rewrites(declarations: &[Decl]) -> Result<Vec<PrecedenceRewrite>> {
    fn push_type<'a>(value: &'a TypeSyntax, expressions: &mut Vec<&'a Expr>) {
        if let Some(bounds) = &value.range {
            expressions.push(&bounds.1);
            expressions.push(&bounds.0);
        }
        for argument in value.args.iter().rev() {
            push_type(argument, expressions);
        }
    }

    fn push_parameters<'a>(values: &'a [Param], expressions: &mut Vec<&'a Expr>) {
        for value in values.iter().rev() {
            if let Some(annotation) = &value.annotation {
                push_type(annotation, expressions);
            }
        }
    }

    fn push_block<'a>(block: &'a Block, expressions: &mut Vec<&'a Expr>) {
        expressions.push(&block.value);
        expressions.extend(block.bindings.iter().rev().map(|(_, value)| value));
    }

    fn push_binders<'a>(binders: &'a [Binder], expressions: &mut Vec<&'a Expr>) {
        expressions.extend(binders.iter().rev().map(|binder| &binder.domain));
    }

    fn push_statements<'a>(statements: &'a [Stmt], expressions: &mut Vec<&'a Expr>) {
        fn flatten<'a>(statements: &'a [Stmt], ordered: &mut Vec<&'a Expr>) {
            let mut lists = vec![statements.iter()];
            while let Some(list) = lists.last_mut() {
                let Some(statement) = list.next() else {
                    lists.pop();
                    continue;
                };
                match &statement.kind {
                    StmtKind::Require(value)
                    | StmtKind::Let(_, value)
                    | StmtKind::Invoke(value) => ordered.push(value),
                    StmtKind::Assert { condition, .. } => {
                        ordered.extend(condition.bindings.iter().map(|(_, value)| value));
                        ordered.push(&condition.value);
                    }
                    StmtKind::Next(next) => {
                        for update in &next.updates {
                            ordered.push(&update.target);
                            ordered.push(&update.value);
                        }
                        ordered.extend(&next.fragments);
                    }
                    StmtKind::Init(update) | StmtKind::Write(update) => {
                        ordered.push(&update.target);
                        ordered.push(&update.value);
                    }
                    StmtKind::Choose { binder, body } => {
                        if let Some((_, _, domain, _)) = binder {
                            ordered.push(domain);
                        }
                        lists.push(body.iter());
                    }
                    StmtKind::Inline(body) => lists.push(body.iter()),
                }
            }
        }
        let mut ordered = Vec::new();
        flatten(statements, &mut ordered);
        expressions.extend(ordered.into_iter().rev());
    }

    let mut expressions = Vec::new();
    for declaration in declarations.iter().rev() {
        match &declaration.kind {
            DeclKind::Record { fields, .. } => push_parameters(fields, &mut expressions),
            DeclKind::Message(constructors) => {
                for constructor in constructors.iter().rev() {
                    push_parameters(&constructor.fields, &mut expressions);
                }
            }
            DeclKind::Param(value) => {
                if let Some(value) = value {
                    push_type(value, &mut expressions);
                }
            }
            DeclKind::Const(value, _) | DeclKind::Derived(value) => expressions.push(value),
            DeclKind::State { domain, annotation } => {
                if let Some(annotation) = annotation {
                    push_type(annotation, &mut expressions);
                }
                if let Some(domain) = domain {
                    expressions.push(domain);
                }
            }
            DeclKind::Init(body) | DeclKind::Step(body) => push_statements(body, &mut expressions),
            DeclKind::Action(parameters, body)
            | DeclKind::Update(parameters, body)
            | DeclKind::Branch(parameters, body) => {
                push_statements(body, &mut expressions);
                push_parameters(parameters, &mut expressions);
            }
            DeclKind::Fn(function) => {
                push_block(&function.body, &mut expressions);
                if let Some(value) = &function.decreases {
                    expressions.push(value);
                }
                if let Some(value) = &function.requires {
                    expressions.push(value);
                }
                if let Some(result) = &function.result {
                    push_type(result, &mut expressions);
                }
                push_parameters(&function.parameters, &mut expressions);
            }
            DeclKind::Property(_, value) | DeclKind::Assume(value) => {
                push_block(value, &mut expressions)
            }
            DeclKind::Spec {
                body,
                fairness,
                action_constraints,
                ..
            } => {
                expressions.extend(fairness.iter().rev().map(|clause| &clause.target));
                expressions.extend(action_constraints.iter().rev().map(|clause| &clause.value));
                if let Some(body) = body {
                    push_block(body, &mut expressions);
                }
            }
            DeclKind::Scenario { values, .. } => {
                expressions.extend(values.iter().rev().map(|(_, value)| value));
            }
            DeclKind::Enum(_) => {}
        }
    }

    let mut output = Vec::new();
    while let Some(value) = expressions.pop() {
        check_binary(value, &mut output)?;
        match &value.kind {
            ExprKind::Unary(_, inner)
            | ExprKind::Parenthesized(inner)
            | ExprKind::After(inner)
            | ExprKind::Member(inner, _)
            | ExprKind::Position(inner, _) => expressions.push(inner),
            ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                expressions.push(right);
                expressions.push(left);
            }
            ExprKind::Call(callee, arguments) => {
                expressions.extend(arguments.iter().rev());
                expressions.push(callee);
            }
            ExprKind::Tuple(values) => expressions.extend(values.iter().rev()),
            ExprKind::Record { copy, fields, .. } => {
                expressions.extend(fields.iter().rev().map(|(_, value, _)| value));
                if let Some(copy) = copy {
                    expressions.push(copy);
                }
            }
            ExprKind::Slice(value, start, stop) => {
                if let Some(stop) = stop {
                    expressions.push(stop);
                }
                if let Some(start) = start {
                    expressions.push(start);
                }
                expressions.push(value);
            }
            ExprKind::MapLiteral { spread, entries } => {
                for (key, value) in entries.iter().rev() {
                    expressions.push(value);
                    expressions.push(key);
                }
                if let Some(spread) = spread {
                    expressions.push(spread);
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
                push_block(value, &mut expressions);
                push_binders(values, &mut expressions);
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
                if let Some(predicate) = predicate {
                    push_block(predicate, &mut expressions);
                }
                expressions.push(value);
                push_binders(values, &mut expressions);
            }
            ExprKind::Quant { domain, value, .. } => {
                push_block(value, &mut expressions);
                expressions.push(domain);
            }
            ExprKind::Lambda(parameters, result, value) => {
                push_block(value, &mut expressions);
                if let Some(result) = result {
                    push_type(result, &mut expressions);
                }
                push_parameters(parameters, &mut expressions);
            }
            ExprKind::Temporal(_, value) => push_block(value, &mut expressions),
            ExprKind::Case(value, arms) => {
                for (_, arm) in arms.iter().rev() {
                    push_block(arm, &mut expressions);
                }
                expressions.push(value);
            }
            ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::String(_)
            | ExprKind::Unreachable(_)
            | ExprKind::Name(_)
            | ExprKind::Prime(_) => {}
        }
    }
    Ok(output)
}
