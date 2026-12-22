use super::*;

pub(super) fn ambiguous_prime(
    authored: String,
    value: &Expr,
    accessor: &Span,
    stateful: &BTreeSet<String>,
    functions: &BTreeSet<String>,
    state_reading_functions: &BTreeSet<String>,
    scope: &ScopeMap<PrimeScope>,
    span: &Span,
) -> Diagnostic {
    let mut current = value.clone();
    prime_root(&mut current, stateful, scope).expect("ambiguous prime has a stateful root");
    let mut next = current.clone();
    fn find_mut<'a>(value: &'a mut Expr, target: &Span) -> Option<&'a mut Expr> {
        if value.span.start == target.start && value.span.end == target.end {
            return Some(value);
        }
        match &mut value.kind {
            ExprKind::Unary(_, value)
            | ExprKind::Parenthesized(value)
            | ExprKind::Member(value, _)
            | ExprKind::Position(value, _)
            | ExprKind::After(value) => find_mut(value, target),
            ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                find_mut(left, target).or_else(|| find_mut(right, target))
            }
            ExprKind::Call(callee, arguments) => find_mut(callee, target).or_else(|| {
                arguments
                    .iter_mut()
                    .find_map(|value| find_mut(value, target))
            }),
            ExprKind::Tuple(values) => values.iter_mut().find_map(|value| find_mut(value, target)),
            ExprKind::Record { copy, fields, .. } => copy
                .as_deref_mut()
                .and_then(|value| find_mut(value, target))
                .or_else(|| {
                    fields
                        .iter_mut()
                        .find_map(|(_, value, _)| find_mut(value, target))
                }),
            ExprKind::Slice(value, start, stop) => find_mut(value, target)
                .or_else(|| {
                    start
                        .as_deref_mut()
                        .and_then(|value| find_mut(value, target))
                })
                .or_else(|| {
                    stop.as_deref_mut()
                        .and_then(|value| find_mut(value, target))
                }),
            _ => None,
        }
    }
    let mut insertions = Vec::new();
    let mut reads = Vec::new();
    let target = find_mut(&mut next, accessor).expect("ambiguous accessor is in the value");
    if let Err(error) = prime_written_reads(
        target,
        stateful,
        functions,
        state_reading_functions,
        scope,
        &mut insertions,
        &mut reads,
    ) {
        return error;
    }
    assert!(!reads.is_empty(), "ambiguous accessor reads state");
    let index = {
        fn find<'a>(value: &'a Expr, target: &Span) -> Option<&'a Expr> {
            if value.span.start == target.start && value.span.end == target.end {
                return Some(value);
            }
            match &value.kind {
                ExprKind::Unary(_, value)
                | ExprKind::Parenthesized(value)
                | ExprKind::Member(value, _)
                | ExprKind::Position(value, _)
                | ExprKind::After(value) => find(value, target),
                ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                    find(left, target).or_else(|| find(right, target))
                }
                ExprKind::Call(callee, arguments) => find(callee, target)
                    .or_else(|| arguments.iter().find_map(|value| find(value, target))),
                ExprKind::Tuple(values) => values.iter().find_map(|value| find(value, target)),
                ExprKind::Record { copy, fields, .. } => copy
                    .as_deref()
                    .and_then(|value| find(value, target))
                    .or_else(|| fields.iter().find_map(|(_, value, _)| find(value, target))),
                ExprKind::Slice(value, start, stop) => find(value, target)
                    .or_else(|| start.as_deref().and_then(|value| find(value, target)))
                    .or_else(|| stop.as_deref().and_then(|value| find(value, target))),
                _ => None,
            }
        }
        find(value, accessor)
            .map(render)
            .unwrap_or_else(|| "index".into())
    };
    span.error(format!(
        "{authored} is ambiguous: the prime also applies to {index}; write {} for the next {index}, or {} for the current {index}",
        render(&next),
        render(&current)
    ))
}
