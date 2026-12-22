use super::*;

pub(super) fn prime_written_reads(
    value: &mut Expr,
    stateful: &BTreeSet<String>,
    functions: &BTreeSet<String>,
    state_reading_functions: &BTreeSet<String>,
    scope: &ScopeMap<PrimeScope>,
    insertions: &mut Vec<usize>,
    reads: &mut Vec<String>,
) -> Result<()> {
    let authored = render(value);
    let mut rooted = value.clone();
    if let Some(root) = prime_root(&mut rooted, stateful, scope) {
        if let Some(accessor) = first_varying_accessor(value, stateful, scope) {
            return Err(ambiguous_prime(
                format!("{authored}'"),
                value,
                &accessor,
                stateful,
                functions,
                state_reading_functions,
                scope,
                &value.span,
            ));
        }
        value.kind = std::mem::replace(&mut rooted.kind, ExprKind::Bool(false));
        insertions.push(root.end);
        reads.push(authored);
        return Ok(());
    }

    match &mut value.kind {
        ExprKind::Parenthesized(inner) => prime_written_reads(
            inner,
            stateful,
            functions,
            state_reading_functions,
            scope,
            insertions,
            reads,
        )?,
        ExprKind::Call(callee, arguments) => {
            let name = render(callee);
            let reads_definition = functions.contains(&name)
                && state_reading_functions.contains(&name)
                && !scope.contains_key(&name);
            let mut argument_insertions = Vec::new();
            let mut argument_reads = Vec::new();
            for argument in arguments {
                prime_written_reads(
                    argument,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                    &mut argument_insertions,
                    &mut argument_reads,
                )?;
            }
            if reads_definition {
                reads.push(authored);
                let inner = Box::new(value.clone());
                value.kind = ExprKind::After(inner);
                insertions.push(value.span.end);
            }
            insertions.extend(argument_insertions);
            reads.extend(argument_reads);
        }
        ExprKind::Unary(_, inner)
        | ExprKind::Member(inner, _)
        | ExprKind::Position(inner, _)
        | ExprKind::After(inner) => prime_written_reads(
            inner,
            stateful,
            functions,
            state_reading_functions,
            scope,
            insertions,
            reads,
        )?,
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            prime_written_reads(
                left,
                stateful,
                functions,
                state_reading_functions,
                scope,
                insertions,
                reads,
            )?;
            prime_written_reads(
                right,
                stateful,
                functions,
                state_reading_functions,
                scope,
                insertions,
                reads,
            )?;
        }
        ExprKind::Tuple(values) => {
            for value in values {
                prime_written_reads(
                    value,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                    insertions,
                    reads,
                )?;
            }
        }
        ExprKind::Record { copy, fields, .. } => {
            if let Some(copy) = copy {
                prime_written_reads(
                    copy,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                    insertions,
                    reads,
                )?;
            }
            for (_, value, _) in fields {
                prime_written_reads(
                    value,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                    insertions,
                    reads,
                )?;
            }
        }
        ExprKind::Slice(inner, start, stop) => {
            for value in [
                Some(inner.as_mut()),
                start.as_deref_mut(),
                stop.as_deref_mut(),
            ]
            .into_iter()
            .flatten()
            {
                prime_written_reads(
                    value,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                    insertions,
                    reads,
                )?;
            }
        }
        ExprKind::MapLiteral { spread, entries } => {
            if let Some(spread) = spread {
                prime_written_reads(
                    spread,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                    insertions,
                    reads,
                )?;
            }
            for (key, value) in entries {
                for value in [key, value] {
                    prime_written_reads(
                        value,
                        stateful,
                        functions,
                        state_reading_functions,
                        scope,
                        insertions,
                        reads,
                    )?;
                }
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
                prime_written_reads(
                    &mut binder.domain,
                    stateful,
                    functions,
                    state_reading_functions,
                    &inner,
                    insertions,
                    reads,
                )?;
                if let Some(pattern) = &binder.pattern {
                    bind_pattern(pattern, &mut inner);
                } else if binder.name != "_" {
                    inner.insert(binder.name.clone(), PrimeScope::Fixed);
                }
            }
            for (_, value) in &mut value.bindings {
                prime_written_reads(
                    value,
                    stateful,
                    functions,
                    state_reading_functions,
                    &inner,
                    insertions,
                    reads,
                )?;
            }
            prime_written_reads(
                &mut value.value,
                stateful,
                functions,
                state_reading_functions,
                &inner,
                insertions,
                reads,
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
                prime_written_reads(
                    &mut binder.domain,
                    stateful,
                    functions,
                    state_reading_functions,
                    &inner,
                    insertions,
                    reads,
                )?;
                if let Some(pattern) = &binder.pattern {
                    bind_pattern(pattern, &mut inner);
                } else if binder.name != "_" {
                    inner.insert(binder.name.clone(), PrimeScope::Fixed);
                }
            }
            prime_written_reads(
                value,
                stateful,
                functions,
                state_reading_functions,
                &inner,
                insertions,
                reads,
            )?;
            if let Some(predicate) = predicate {
                for (_, value) in &mut predicate.bindings {
                    prime_written_reads(
                        value,
                        stateful,
                        functions,
                        state_reading_functions,
                        &inner,
                        insertions,
                        reads,
                    )?;
                }
                prime_written_reads(
                    &mut predicate.value,
                    stateful,
                    functions,
                    state_reading_functions,
                    &inner,
                    insertions,
                    reads,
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
            prime_written_reads(
                domain,
                stateful,
                functions,
                state_reading_functions,
                scope,
                insertions,
                reads,
            )?;
            let mut inner = scope.clone();
            if let Some(pattern) = pattern {
                bind_pattern(pattern, &mut inner);
            } else if binder != "_" {
                inner.insert(binder.clone(), PrimeScope::Fixed);
            }
            for (_, value) in &mut value.bindings {
                prime_written_reads(
                    value,
                    stateful,
                    functions,
                    state_reading_functions,
                    &inner,
                    insertions,
                    reads,
                )?;
            }
            prime_written_reads(
                &mut value.value,
                stateful,
                functions,
                state_reading_functions,
                &inner,
                insertions,
                reads,
            )?;
        }
        ExprKind::Lambda(parameters, _, body) => {
            let mut inner = scope.clone();
            for parameter in parameters {
                inner.insert(parameter.name.clone(), PrimeScope::Fixed);
            }
            for (_, value) in &mut body.bindings {
                prime_written_reads(
                    value,
                    stateful,
                    functions,
                    state_reading_functions,
                    &inner,
                    insertions,
                    reads,
                )?;
            }
            prime_written_reads(
                &mut body.value,
                stateful,
                functions,
                state_reading_functions,
                &inner,
                insertions,
                reads,
            )?;
        }
        ExprKind::Case(input, arms) => {
            prime_written_reads(
                input,
                stateful,
                functions,
                state_reading_functions,
                scope,
                insertions,
                reads,
            )?;
            for (pattern, body) in arms {
                let mut inner = scope.clone();
                bind_pattern(pattern, &mut inner);
                for (_, value) in &mut body.bindings {
                    prime_written_reads(
                        value,
                        stateful,
                        functions,
                        state_reading_functions,
                        &inner,
                        insertions,
                        reads,
                    )?;
                }
                prime_written_reads(
                    &mut body.value,
                    stateful,
                    functions,
                    state_reading_functions,
                    &inner,
                    insertions,
                    reads,
                )?;
            }
        }
        ExprKind::Temporal(_, body) => {
            for (_, value) in &mut body.bindings {
                prime_written_reads(
                    value,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                    insertions,
                    reads,
                )?;
            }
            prime_written_reads(
                &mut body.value,
                stateful,
                functions,
                state_reading_functions,
                scope,
                insertions,
                reads,
            )?;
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
