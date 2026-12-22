use super::*;

pub(super) fn prime_written_expression(
    value: &mut Expr,
    stateful: &BTreeSet<String>,
    functions: &BTreeSet<String>,
    state_reading_functions: &BTreeSet<String>,
    scope: &ScopeMap<PrimeScope>,
) {
    crate::stack::maybe_grow(|| {
        prime_written_expression_inner(value, stateful, functions, state_reading_functions, scope)
    })
}

pub(super) fn prime_written_expression_inner(
    value: &mut Expr,
    stateful: &BTreeSet<String>,
    functions: &BTreeSet<String>,
    state_reading_functions: &BTreeSet<String>,
    scope: &ScopeMap<PrimeScope>,
) {
    let prime_block = |block: &mut Block, outer: &ScopeMap<PrimeScope>| {
        let mut inner = outer.clone();
        for (name, binding) in &mut block.bindings {
            prime_written_expression(
                binding,
                stateful,
                functions,
                state_reading_functions,
                &inner,
            );
            inner.insert(name.clone(), PrimeScope::Let(Box::new(binding.clone())));
        }
        prime_written_expression(
            &mut block.value,
            stateful,
            functions,
            state_reading_functions,
            &inner,
        );
    };
    match &mut value.kind {
        ExprKind::Name(name) if stateful.contains(name) && !scope.contains_key(name) => {
            value.kind = ExprKind::Prime(name.clone());
        }
        ExprKind::Parenthesized(inner) => {
            prime_written_expression(inner, stateful, functions, state_reading_functions, scope)
        }
        ExprKind::Call(callee, arguments) => {
            for argument in arguments {
                prime_written_expression(
                    argument,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                );
            }
            let name = render(callee);
            if functions.contains(&name)
                && state_reading_functions.contains(&name)
                && !scope.contains_key(&name)
            {
                value.kind = ExprKind::After(Box::new(value.clone()));
            }
        }
        ExprKind::Unary(_, inner) | ExprKind::Member(inner, _) | ExprKind::Position(inner, _) => {
            prime_written_expression(inner, stateful, functions, state_reading_functions, scope)
        }
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            prime_written_expression(left, stateful, functions, state_reading_functions, scope);
            prime_written_expression(right, stateful, functions, state_reading_functions, scope);
        }
        ExprKind::Tuple(values) => {
            for value in values {
                prime_written_expression(
                    value,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                );
            }
        }
        ExprKind::Record { copy, fields, .. } => {
            if let Some(copy) = copy {
                prime_written_expression(copy, stateful, functions, state_reading_functions, scope);
            }
            for (_, value, _) in fields {
                prime_written_expression(
                    value,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                );
            }
        }
        ExprKind::Slice(value, start, stop) => {
            for value in [
                Some(value.as_mut()),
                start.as_deref_mut(),
                stop.as_deref_mut(),
            ]
            .into_iter()
            .flatten()
            {
                prime_written_expression(
                    value,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                );
            }
        }
        ExprKind::MapLiteral { spread, entries } => {
            if let Some(spread) = spread {
                prime_written_expression(
                    spread,
                    stateful,
                    functions,
                    state_reading_functions,
                    scope,
                );
            }
            for (key, value) in entries {
                for value in [key, value] {
                    prime_written_expression(
                        value,
                        stateful,
                        functions,
                        state_reading_functions,
                        scope,
                    );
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
                prime_written_expression(
                    &mut binder.domain,
                    stateful,
                    functions,
                    state_reading_functions,
                    &inner,
                );
                if let Some(pattern) = &binder.pattern {
                    bind_pattern(pattern, &mut inner);
                } else if binder.name != "_" {
                    inner.insert(binder.name.clone(), PrimeScope::Fixed);
                }
            }
            prime_block(value, &inner);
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
                prime_written_expression(
                    &mut binder.domain,
                    stateful,
                    functions,
                    state_reading_functions,
                    &inner,
                );
                if let Some(pattern) = &binder.pattern {
                    bind_pattern(pattern, &mut inner);
                } else if binder.name != "_" {
                    inner.insert(binder.name.clone(), PrimeScope::Fixed);
                }
            }
            prime_written_expression(value, stateful, functions, state_reading_functions, &inner);
            if let Some(predicate) = predicate {
                prime_block(predicate, &inner);
            }
        }
        ExprKind::Quant {
            binder,
            pattern,
            domain,
            value,
            ..
        } => {
            prime_written_expression(domain, stateful, functions, state_reading_functions, scope);
            let mut inner = scope.clone();
            if let Some(pattern) = pattern {
                bind_pattern(pattern, &mut inner);
            } else if binder != "_" {
                inner.insert(binder.clone(), PrimeScope::Fixed);
            }
            prime_block(value, &inner);
        }
        ExprKind::Lambda(parameters, _, body) => {
            let mut inner = scope.clone();
            for parameter in parameters {
                if parameter.name != "_" {
                    inner.insert(parameter.name.clone(), PrimeScope::Fixed);
                }
            }
            prime_block(body, &inner);
        }
        ExprKind::Case(input, arms) => {
            prime_written_expression(input, stateful, functions, state_reading_functions, scope);
            for (pattern, body) in arms {
                let mut inner = scope.clone();
                bind_pattern(pattern, &mut inner);
                prime_block(body, &inner);
            }
        }
        ExprKind::Temporal(_, body) => prime_block(body, scope),
        ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Unreachable(_)
        | ExprKind::Name(_)
        | ExprKind::Prime(_)
        | ExprKind::After(_) => {}
    }
}
