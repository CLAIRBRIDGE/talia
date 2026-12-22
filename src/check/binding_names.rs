use super::*;

pub(super) fn validate_block_names(block: &Block) -> Result<()> {
    for (name, value) in &block.bindings {
        validate_snake_name(name, &block.span)?;
        validate_expression_names(value)?;
    }
    validate_expression_names(&block.value)
}

pub(super) fn validate_statement_names(
    statements: &[Stmt],
    names: &crate::modules::NameTable,
) -> Result<()> {
    for statement in statements {
        match &statement.kind {
            StmtKind::Require(value) | StmtKind::Invoke(value) => validate_expression_names(value)?,
            StmtKind::Assert {
                name,
                name_span,
                condition,
            } => {
                let authored = names.short(name);
                validate_snake_name(authored.rsplit('.').next().unwrap_or(authored), name_span)?;
                validate_block_names(condition)?;
            }
            StmtKind::Let(name, value) => {
                validate_snake_name(name, &statement.span)?;
                validate_expression_names(value)?;
            }
            StmtKind::Next(next) => {
                for update in &next.updates {
                    validate_expression_names(&update.target)?;
                    validate_expression_names(&update.value)?;
                    if let Some(guard) = &update.guard {
                        validate_expression_names(guard)?;
                    }
                }
                for fragment in &next.fragments {
                    validate_expression_names(fragment)?;
                }
            }
            StmtKind::Init(update) | StmtKind::Write(update) => {
                validate_expression_names(&update.target)?;
                validate_expression_names(&update.value)?;
                if let Some(guard) = &update.guard {
                    validate_expression_names(guard)?;
                }
            }
            StmtKind::Choose { binder, body } => {
                if let Some((name, pattern, domain, _)) = binder {
                    validate_binder_name(name, pattern.as_ref(), &statement.span)?;
                    validate_expression_names(domain)?;
                }
                validate_statement_names(body, names)?;
            }
            StmtKind::Inline(body) => validate_statement_names(body, names)?,
        }
    }
    Ok(())
}

pub(super) fn validate_binder_name(
    name: &str,
    pattern: Option<&Pattern>,
    span: &Span,
) -> Result<()> {
    if let Some(pattern) = pattern {
        validate_pattern_names(pattern, span)
    } else {
        validate_snake_name(name, span)
    }
}

pub(super) fn validate_pattern_names(pattern: &Pattern, span: &Span) -> Result<()> {
    match pattern {
        Pattern::Name(name) if name == "_" => Ok(()),
        Pattern::Name(name) if Pattern::names_constructor(name) => Ok(()),
        Pattern::Name(name) => validate_snake_name(name, span),
        Pattern::Tuple(values) => {
            for value in values {
                validate_pattern_names(value, span)?;
            }
            Ok(())
        }
        Pattern::Constructor { fields, .. } => {
            for field in fields {
                if field.binding != "_" {
                    validate_snake_name(&field.binding, &field.span)?;
                }
            }
            Ok(())
        }
    }
}

pub(super) fn validate_expression_names(expression: &Expr) -> Result<()> {
    crate::stack::maybe_grow(|| validate_expression_names_inner(expression))
}

pub(super) fn validate_expression_names_inner(expression: &Expr) -> Result<()> {
    match &expression.kind {
        ExprKind::Unary(_, value) | ExprKind::Parenthesized(value) | ExprKind::After(value) => {
            validate_expression_names(value)
        }
        ExprKind::Temporal(_, block) => validate_block_names(block),
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            validate_expression_names(left)?;
            validate_expression_names(right)
        }
        ExprKind::Call(callee, arguments) => {
            validate_expression_names(callee)?;
            for argument in arguments {
                validate_expression_names(argument)?;
            }
            Ok(())
        }
        ExprKind::Tuple(values) => {
            for value in values {
                validate_expression_names(value)?;
            }
            Ok(())
        }
        ExprKind::Record { copy, fields, .. } => {
            if let Some(copy) = copy {
                validate_expression_names(copy)?;
            }
            for (_, value, _) in fields {
                validate_expression_names(value)?;
            }
            Ok(())
        }
        ExprKind::Member(value, _) | ExprKind::Position(value, _) => {
            validate_expression_names(value)
        }
        ExprKind::Slice(value, start, end) => {
            validate_expression_names(value)?;
            if let Some(start) = start {
                validate_expression_names(start)?;
            }
            if let Some(end) = end {
                validate_expression_names(end)?;
            }
            Ok(())
        }
        ExprKind::MapLiteral { spread, entries } => {
            if let Some(spread) = spread {
                validate_expression_names(spread)?;
            }
            for (key, value) in entries {
                validate_expression_names(key)?;
                validate_expression_names(value)?;
            }
            Ok(())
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
            validate_comprehension_names(binders)?;
            validate_block_names(value)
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
            validate_comprehension_names(binders)?;
            validate_expression_names(value)?;
            if let Some(predicate) = predicate {
                validate_block_names(predicate)?;
            }
            Ok(())
        }
        ExprKind::Quant {
            binder,
            pattern,
            domain,
            value,
            ..
        } => {
            validate_binder_name(binder, pattern.as_ref(), &expression.span)?;
            validate_expression_names(domain)?;
            validate_block_names(value)
        }
        ExprKind::Lambda(parameters, _, body) => {
            validate_parameters(parameters)?;
            validate_block_names(body)
        }
        ExprKind::Case(value, arms) => {
            validate_expression_names(value)?;
            for (pattern, body) in arms {
                validate_pattern_names(pattern, &body.span)?;
                validate_block_names(body)?;
            }
            Ok(())
        }
        ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Unreachable(_)
        | ExprKind::Name(_)
        | ExprKind::Prime(_) => Ok(()),
    }
}

pub(super) fn validate_comprehension_names(binders: &[Binder]) -> Result<()> {
    for binder in binders {
        validate_binder_name(&binder.name, binder.pattern.as_ref(), &binder.domain.span)?;
        validate_expression_names(&binder.domain)?;
    }
    Ok(())
}
