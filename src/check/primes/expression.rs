use super::*;

pub(super) fn expression_inner(
    value: &mut Expr,
    top_level_names: &BTreeSet<String>,
    stateful: &BTreeSet<String>,
    functions: &BTreeSet<String>,
    state_reading_functions: &BTreeSet<String>,
    scope: &ScopeMap<PrimeScope>,
    output: &mut Vec<PrimeRewrite>,
) -> Result<()> {
    if let ExprKind::Prime(name) = &value.kind
        && let Some(PrimeScope::Let(binding)) = scope.get(name)
    {
        let mut next = binding.as_ref().clone();
        prime_written_expression(
            &mut next,
            stateful,
            functions,
            state_reading_functions,
            scope,
        );
        return Err(value.span.error(format!(
            "{name} is a let value, fixed when it is computed; for the next value write {}, or declare derived {name}",
            render(&next)
        )));
    }
    if let ExprKind::Call(callee, arguments) = &value.kind
        && let ExprKind::Prime(name) = &callee.kind
        && functions.contains(name)
    {
        let arguments = arguments.iter().map(render).collect::<Vec<_>>().join(", ");
        return Err(value.span.error(format!(
            "{name} is a function and has no next state; only its result changes; write {name}({arguments})'"
        )));
    }

    if let ExprKind::Index(base, index) = &value.kind
        && let ExprKind::Prime(name) = &base.kind
        && let Some((root_name, field)) = name.split_once('.')
        && stateful.contains(root_name)
        && !stateful.contains(name)
    {
        if let Some(accessor) = varies_with_step(index, stateful, scope).then(|| index.span.clone())
        {
            let authored = format!("{root_name}[{}].{field}'", render(index));
            let authored_value = Expr {
                kind: ExprKind::Member(
                    Box::new(Expr {
                        kind: ExprKind::Index(
                            Box::new(Expr {
                                kind: ExprKind::Name(root_name.into()),
                                span: root_span(&value.span, root_name),
                            }),
                            index.clone(),
                        ),
                        span: value.span.clone(),
                    }),
                    field.into(),
                ),
                span: value.span.clone(),
            };
            return Err(ambiguous_prime(
                authored,
                &authored_value,
                &accessor,
                stateful,
                functions,
                state_reading_functions,
                scope,
                &value.span,
            ));
        }
        let span = value.span.clone();
        let root = root_span(&span, root_name);
        let primed = Expr {
            kind: ExprKind::Prime(root_name.into()),
            span: root.clone(),
        };
        let indexed = Expr {
            kind: ExprKind::Index(Box::new(primed), index.clone()),
            span: span.generated("primed-index"),
        };
        value.kind = ExprKind::Member(Box::new(indexed), field.into());
        let canonical = expression_key(value);
        output.push(PrimeRewrite {
            span,
            insertions: vec![root.end],
            value_end: value.span.end.saturating_sub(1),
            remove_trailing: true,
            message: format!("write {canonical}"),
            canonical,
        });
        return Ok(());
    }

    if let ExprKind::Prime(name) = &value.kind
        && let Some((root_name, field)) = name.split_once('.')
        && stateful.contains(root_name)
        && !stateful.contains(name)
    {
        let span = value.span.clone();
        let root = root_span(&span, root_name);
        value.kind = ExprKind::Member(
            Box::new(Expr {
                kind: ExprKind::Prime(root_name.into()),
                span: root.clone(),
            }),
            field.into(),
        );
        let canonical = expression_key(value);
        output.push(PrimeRewrite {
            span,
            insertions: vec![root.end],
            value_end: value.span.end.saturating_sub(1),
            remove_trailing: true,
            message: format!("write {canonical}"),
            canonical,
        });
        return Ok(());
    }

    match &mut value.kind {
        ExprKind::Parenthesized(inner) => expression(
            inner,
            top_level_names,
            stateful,
            functions,
            state_reading_functions,
            scope,
            output,
        )?,
        ExprKind::After(_) => {
            return super::after_expression::after_expression(
                value,
                top_level_names,
                stateful,
                functions,
                state_reading_functions,
                scope,
                output,
            );
        }
        ExprKind::Unary(_, inner) | ExprKind::Member(inner, _) | ExprKind::Position(inner, _) => {
            expression(
                inner,
                top_level_names,
                stateful,
                functions,
                state_reading_functions,
                scope,
                output,
            )?
        }
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            expression(
                left,
                top_level_names,
                stateful,
                functions,
                state_reading_functions,
                scope,
                output,
            )?;
            expression(
                right,
                top_level_names,
                stateful,
                functions,
                state_reading_functions,
                scope,
                output,
            )?;
        }
        ExprKind::Call(callee, arguments) => {
            expression(
                callee,
                top_level_names,
                stateful,
                functions,
                state_reading_functions,
                scope,
                output,
            )?;
            for argument in arguments {
                expression(
                    argument,
                    top_level_names,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                    output,
                )?;
            }
        }
        ExprKind::Tuple(values) => {
            for value in values {
                expression(
                    value,
                    top_level_names,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                    output,
                )?;
            }
        }
        ExprKind::Record { copy, fields, .. } => {
            if let Some(copy) = copy {
                expression(
                    copy,
                    top_level_names,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                    output,
                )?;
            }
            for (_, value, _) in fields {
                expression(
                    value,
                    top_level_names,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                    output,
                )?;
            }
        }
        ExprKind::Slice(inner, start, stop) => {
            expression(
                inner,
                top_level_names,
                stateful,
                functions,
                state_reading_functions,
                scope,
                output,
            )?;
            if let Some(start) = start {
                expression(
                    start,
                    top_level_names,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                    output,
                )?;
            }
            if let Some(stop) = stop {
                expression(
                    stop,
                    top_level_names,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                    output,
                )?;
            }
        }
        ExprKind::MapLiteral { spread, entries } => {
            if let Some(spread) = spread {
                expression(
                    spread,
                    top_level_names,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                    output,
                )?;
            }
            for (key, value) in entries {
                expression(
                    key,
                    top_level_names,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                    output,
                )?;
                expression(
                    value,
                    top_level_names,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                    output,
                )?;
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
            let mut inner = scope.clone();
            for binder in binders {
                expression(
                    &mut binder.domain,
                    top_level_names,
                    stateful,
                    functions,
                    state_reading_functions,
                    &inner,
                    output,
                )?;
                if let Some(pattern) = &binder.pattern {
                    bind_pattern(pattern, &mut inner);
                } else if binder.name != "_" {
                    inner.insert(binder.name.clone(), PrimeScope::Fixed);
                }
            }
            block(
                value,
                top_level_names,
                stateful,
                functions,
                state_reading_functions,
                &inner,
                output,
            )?;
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
            let mut inner = scope.clone();
            for binder in binders {
                expression(
                    &mut binder.domain,
                    top_level_names,
                    stateful,
                    functions,
                    state_reading_functions,
                    &inner,
                    output,
                )?;
                if let Some(pattern) = &binder.pattern {
                    bind_pattern(pattern, &mut inner);
                } else if binder.name != "_" {
                    inner.insert(binder.name.clone(), PrimeScope::Fixed);
                }
            }
            expression(
                value,
                top_level_names,
                stateful,
                functions,
                state_reading_functions,
                &inner,
                output,
            )?;
            if let Some(predicate) = predicate {
                block(
                    predicate,
                    top_level_names,
                    stateful,
                    functions,
                    state_reading_functions,
                    &inner,
                    output,
                )?;
            }
        }
        ExprKind::Quant {
            binder,
            pattern,
            domain,
            value,
            ..
        } => {
            expression(
                domain,
                top_level_names,
                stateful,
                functions,
                state_reading_functions,
                scope,
                output,
            )?;
            let mut inner = scope.clone();
            if let Some(pattern) = pattern {
                bind_pattern(pattern, &mut inner);
            } else if binder != "_" {
                inner.insert(binder.clone(), PrimeScope::Fixed);
            }
            block(
                value,
                top_level_names,
                stateful,
                functions,
                state_reading_functions,
                &inner,
                output,
            )?;
        }
        ExprKind::Lambda(parameters, _, body) => {
            let mut inner = scope.clone();
            for parameter in parameters {
                if parameter.name != "_" {
                    inner.insert(parameter.name.clone(), PrimeScope::Fixed);
                }
            }
            block(
                body,
                top_level_names,
                stateful,
                functions,
                state_reading_functions,
                &inner,
                output,
            )?;
        }
        ExprKind::Temporal(_, body) => {
            block(
                body,
                top_level_names,
                stateful,
                functions,
                state_reading_functions,
                scope,
                output,
            )?;
        }
        ExprKind::Case(input, arms) => {
            expression(
                input,
                top_level_names,
                stateful,
                functions,
                state_reading_functions,
                scope,
                output,
            )?;
            for (pattern, arm) in arms {
                let mut inner = scope.clone();
                bind_pattern(pattern, &mut inner);
                block(
                    arm,
                    top_level_names,
                    stateful,
                    functions,
                    state_reading_functions,
                    &inner,
                    output,
                )?;
            }
        }
        ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Unreachable(_)
        | ExprKind::Name(_)
        | ExprKind::Prime(_) => {}
    }
    Ok(())
}
