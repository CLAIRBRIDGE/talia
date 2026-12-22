use super::*;

pub(super) fn validate_declarations(source: &Source<'_>, declarations: &[Decl]) -> Result<()> {
    for declaration in declarations {
        validate_declaration(source, declaration)?;
    }
    Ok(())
}

pub(super) fn validate_declaration(source: &Source<'_>, declaration: &Decl) -> Result<()> {
    match &declaration.kind {
        DeclKind::Const(expression, _) | DeclKind::Derived(expression) => {
            validate_expression(expression)
        }
        DeclKind::State {
            domain: Some(expression),
            ..
        } => validate_expression(expression),
        DeclKind::Init(body)
        | DeclKind::Action(_, body)
        | DeclKind::Update(_, body)
        | DeclKind::Step(body) => validate_statements(source, body),
        DeclKind::Fn(function) => {
            if let Some(requires) = &function.requires {
                validate_expression(requires)?;
            }
            if let Some(decreases) = &function.decreases {
                validate_expression(decreases)?;
            }
            for (_, expression) in &function.body.bindings {
                validate_expression(expression)?;
            }
            validate_expression(&function.body.value)
        }
        DeclKind::Assume(block) | DeclKind::Property(_, block) => {
            for (_, expression) in &block.bindings {
                validate_expression(expression)?;
            }
            validate_expression(&block.value)
        }
        DeclKind::Scenario { values, .. } => {
            for (_, expression) in values {
                validate_expression(expression)?;
            }
            Ok(())
        }
        DeclKind::Spec { fairness, .. } => {
            for clause in fairness {
                validate_expression(&clause.target)?;
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

pub(super) fn validate_statements(source: &Source<'_>, statements: &[Stmt]) -> Result<()> {
    for statement in statements {
        match &statement.kind {
            StmtKind::Require(expression)
            | StmtKind::Let(_, expression)
            | StmtKind::Invoke(expression) => validate_expression(expression)?,
            StmtKind::Assert { condition, .. } => {
                for (_, expression) in &condition.bindings {
                    validate_expression(expression)?;
                }
                validate_expression(&condition.value)?;
            }
            StmtKind::Next(next) => {
                for authored in &next.authored_updates {
                    if !authored.primed {
                        let target = source.text(&authored.target);
                        let value = next
                            .updates
                            .iter()
                            .find(|update| update.span.start == authored.target.start)
                            .map(|update| source.text(&update.value.span))
                            .unwrap_or("value");
                        return Err(authored.target.error(format!(
                            "to change {target}, write {target}' = {value} (the ' means \"after this step\")"
                        )));
                    }
                }
                for update in &next.updates {
                    validate_expression(&update.value)?;
                }
                for fragment in &next.fragments {
                    validate_expression(fragment)?;
                }
            }
            StmtKind::Init(update) | StmtKind::Write(update) => validate_expression(&update.value)?,
            StmtKind::Inline(body) | StmtKind::Choose { body, .. } => {
                validate_statements(source, body)?
            }
        }
    }
    Ok(())
}

pub(super) fn validate_expression(expression: &Expr) -> Result<()> {
    let mut pending = vec![expression];
    while let Some(expression) = pending.pop() {
        match &expression.kind {
            ExprKind::Call(callee, _) if matches!(&callee.kind, ExprKind::Name(name) if name == "$enabled") =>
                {}
            ExprKind::Name(name) if matches!(name.as_str(), "state" | "init" | "step") => {
                return Err(expression
                    .span
                    .error(format!("{name} is a keyword, not a value")));
            }
            _ => pending.extend(expression_children(expression)),
        }
    }
    Ok(())
}

pub(super) fn expression_children(expression: &Expr) -> Vec<&Expr> {
    match &expression.kind {
        ExprKind::Unary(_, value)
        | ExprKind::Parenthesized(value)
        | ExprKind::After(value)
        | ExprKind::Member(value, _)
        | ExprKind::Position(value, _) => {
            vec![value]
        }
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => vec![left, right],
        ExprKind::Call(callee, arguments) => {
            let mut values = vec![callee.as_ref()];
            values.extend(arguments);
            values
        }
        ExprKind::Tuple(values) => values.iter().collect(),
        ExprKind::Record { copy, fields, .. } => copy
            .iter()
            .map(AsRef::as_ref)
            .chain(fields.iter().map(|(_, value, _)| value))
            .collect(),
        ExprKind::MapLiteral { spread, entries } => spread
            .iter()
            .map(AsRef::as_ref)
            .chain(entries.iter().flat_map(|(key, value)| [key, value]))
            .collect(),
        ExprKind::Map { binders, value } => binders
            .iter()
            .map(|binder| &binder.domain)
            .chain(value.bindings.iter().map(|(_, value)| value))
            .chain(std::iter::once(&value.value))
            .collect(),
        ExprKind::Quant { domain, value, .. } => std::iter::once(domain.as_ref())
            .chain(value.bindings.iter().map(|(_, value)| value))
            .chain(std::iter::once(&value.value))
            .collect(),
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
            let mut children = binders
                .iter()
                .map(|binder| &binder.domain)
                .collect::<Vec<_>>();
            if let Some(predicate) = predicate {
                children.extend(predicate.bindings.iter().map(|(_, value)| value));
                children.push(&predicate.value);
            }
            children.push(value);
            children
        }
        ExprKind::SetFilter { binders, predicate }
        | ExprKind::ListFilter { binders, predicate } => binders
            .iter()
            .map(|binder| &binder.domain)
            .chain(predicate.bindings.iter().map(|(_, value)| value))
            .chain(std::iter::once(&predicate.value))
            .collect(),
        ExprKind::Slice(value, start, stop) => std::iter::once(value.as_ref())
            .chain(start.iter().map(AsRef::as_ref))
            .chain(stop.iter().map(AsRef::as_ref))
            .collect(),
        ExprKind::Lambda(_, _, block) | ExprKind::Temporal(_, block) => block
            .bindings
            .iter()
            .map(|(_, value)| value)
            .chain(std::iter::once(&block.value))
            .collect(),
        ExprKind::Case(value, arms) => std::iter::once(value.as_ref())
            .chain(arms.iter().flat_map(|(_, block)| {
                block
                    .bindings
                    .iter()
                    .map(|(_, value)| value)
                    .chain(std::iter::once(&block.value))
            }))
            .collect(),
        _ => Vec::new(),
    }
}
