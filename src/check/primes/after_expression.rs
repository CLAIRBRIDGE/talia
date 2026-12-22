use super::*;

pub(super) fn after_expression(
    value: &mut Expr,
    top_level_names: &BTreeSet<String>,
    stateful: &BTreeSet<String>,
    functions: &BTreeSet<String>,
    state_reading_functions: &BTreeSet<String>,
    scope: &ScopeMap<PrimeScope>,
    output: &mut Vec<PrimeRewrite>,
) -> Result<()> {
    let ExprKind::After(inner) = &mut value.kind else {
        unreachable!("after dispatch")
    };

    expression(
        inner,
        top_level_names,
        stateful,
        functions,
        state_reading_functions,
        scope,
        output,
    )?;
    if let ExprKind::Call(callee, arguments) = &inner.unparenthesized().kind
        && arguments
            .iter()
            .all(|argument| crate::modules::lifted_index(&callee.span, &argument.span))
        && let Some(name) = call_name(callee)
    {
        return Err(value.span.error(format!(
                    "{name}() has no arguments, so it is not primed; declare derived {name} = ... and write {name}'"
                )));
    }
    if expr_reads_after(inner) {
        if let ExprKind::Call(_, arguments) = &mut inner.as_mut().unparenthesized_mut().kind {
            for argument in arguments {
                strip_call_argument_primes(argument);
            }
        }
        return Ok(());
    }
    let inner_end = inner.unparenthesized().span.end;
    let mut insertions = Vec::new();
    let mut reads = Vec::new();
    let authored = render(inner);
    let mut current_call = inner.unparenthesized().clone();
    let mut first_state_reading_argument = None;
    let call = matches!(inner.unparenthesized().kind, ExprKind::Call(..));
    let whole_value = {
        let mut rooted = inner.unparenthesized().clone();
        prime_root(&mut rooted, stateful, scope).is_some()
    };
    if let ExprKind::Call(_, arguments) = &mut inner.as_mut().unparenthesized_mut().kind {
        for (index, argument) in arguments.iter_mut().enumerate() {
            let mut argument_insertions = Vec::new();
            let mut argument_reads = Vec::new();
            prime_written_reads(
                argument,
                stateful,
                functions,
                state_reading_functions,
                scope,
                &mut argument_insertions,
                &mut argument_reads,
            )?;
            if !argument_reads.is_empty() && first_state_reading_argument.is_none() {
                first_state_reading_argument = Some(index);
            }
            insertions.extend(argument_insertions);
            reads.extend(argument_reads);
        }
    } else {
        prime_written_reads(
            inner,
            stateful,
            functions,
            state_reading_functions,
            scope,
            &mut insertions,
            &mut reads,
        )?;
    }
    if !reads.is_empty() {
        let span = inner.unparenthesized().span.through(&value.span);
        if !call {
            value.kind = inner.unparenthesized().kind.clone();
        }
        let canonical = render(value);
        let applies = list_reads(&reads);
        if let Some(index) = first_state_reading_argument {
            let name = fresh_let_name(top_level_names, scope);
            let ExprKind::Call(_, arguments) = &mut current_call.kind else {
                unreachable!("a state-reading call argument belongs to a call")
            };
            let binding = render(&arguments[index]);
            arguments[index].kind = ExprKind::Name(name.clone());
            let current = format!("{}'", render(&current_call));
            return Err(span.error(format!(
                        "{authored}' is ambiguous: the prime also applies to {applies}; write {canonical} for the next {applies}, or let {name} = {binding} and write {current} for the current {applies}"
                    )));
        }
        let message = if whole_value {
            format!("write {canonical}")
        } else if call {
            format!("the prime also applies to {applies}; write {canonical}")
        } else {
            format!("the prime applies to {applies}; write {canonical}")
        };
        if value.span.start < value.span.end {
            output.push(PrimeRewrite {
                span,
                insertions,
                value_end: inner_end,
                remove_trailing: !call,
                canonical,
                message,
            });
        }
        normalize_explicit_call_primes(value);
    }

    Ok(())
}
