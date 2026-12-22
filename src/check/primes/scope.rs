use super::*;

#[derive(Clone)]
pub(super) enum PrimeScope {
    Fixed,
    Let(Box<Expr>),
}

pub(super) fn root_span(span: &Span, name: &str) -> Span {
    let mut root = span.clone();
    root.end = root.start + name.encode_utf16().count();
    root
}

pub(super) fn prime_root(
    expression: &mut Expr,
    stateful: &BTreeSet<String>,
    scope: &ScopeMap<PrimeScope>,
) -> Option<Span> {
    match &mut expression.kind {
        ExprKind::Parenthesized(inner) => prime_root(inner, stateful, scope),
        ExprKind::Name(name) if stateful.contains(name) && !scope.contains_key(name) => {
            let root = expression.span.clone();
            expression.kind = ExprKind::Prime(name.clone());
            Some(root)
        }
        ExprKind::Index(value, _)
        | ExprKind::Member(value, _)
        | ExprKind::Position(value, _)
        | ExprKind::Slice(value, _, _) => prime_root(value, stateful, scope),
        _ => None,
    }
}

pub(super) fn bind_pattern(pattern: &Pattern, scope: &mut ScopeMap<PrimeScope>) {
    match pattern {
        Pattern::Name(name) => {
            if name != "_" {
                scope.insert(name.clone(), PrimeScope::Fixed);
            }
        }
        Pattern::Tuple(values) => {
            for value in values {
                bind_pattern(value, scope);
            }
        }
        Pattern::Constructor { fields, .. } => {
            for field in fields {
                if field.binding != "_" {
                    scope.insert(field.binding.clone(), PrimeScope::Fixed);
                }
            }
        }
    }
}

pub(super) fn varies_with_step(
    value: &Expr,
    stateful: &BTreeSet<String>,
    scope: &ScopeMap<PrimeScope>,
) -> bool {
    crate::stack::maybe_grow(|| varies_with_step_inner(value, stateful, scope))
}

pub(super) fn varies_with_step_inner(
    value: &Expr,
    stateful: &BTreeSet<String>,
    scope: &ScopeMap<PrimeScope>,
) -> bool {
    let block_varies = |block: &Block, outer: &ScopeMap<PrimeScope>| {
        let mut inner = outer.clone();
        for (name, value) in &block.bindings {
            inner.insert(name.clone(), PrimeScope::Let(Box::new(value.clone())));
        }
        varies_with_step(&block.value, stateful, &inner)
    };
    match &value.kind {
        ExprKind::Name(name) => !scope.contains_key(name) && stateful.contains(name),
        ExprKind::Prime(_) | ExprKind::After(_) | ExprKind::Call(_, _) => true,
        ExprKind::Unary(_, value)
        | ExprKind::Parenthesized(value)
        | ExprKind::Member(value, _)
        | ExprKind::Position(value, _) => varies_with_step(value, stateful, scope),
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            varies_with_step(left, stateful, scope) || varies_with_step(right, stateful, scope)
        }
        ExprKind::Tuple(values) => values
            .iter()
            .any(|value| varies_with_step(value, stateful, scope)),
        ExprKind::Record { copy, fields, .. } => {
            copy.as_deref()
                .is_some_and(|value| varies_with_step(value, stateful, scope))
                || fields
                    .iter()
                    .any(|(_, value, _)| varies_with_step(value, stateful, scope))
        }
        ExprKind::Slice(value, start, stop) => {
            varies_with_step(value, stateful, scope)
                || start
                    .as_deref()
                    .is_some_and(|value| varies_with_step(value, stateful, scope))
                || stop
                    .as_deref()
                    .is_some_and(|value| varies_with_step(value, stateful, scope))
        }
        ExprKind::MapLiteral { spread, entries } => {
            spread
                .as_deref()
                .is_some_and(|value| varies_with_step(value, stateful, scope))
                || entries.iter().any(|(key, value)| {
                    varies_with_step(key, stateful, scope)
                        || varies_with_step(value, stateful, scope)
                })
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
            let mut varies = false;
            for binder in binders {
                varies |= varies_with_step(&binder.domain, stateful, &inner);
                if let Some(pattern) = &binder.pattern {
                    bind_pattern(pattern, &mut inner);
                } else if binder.name != "_" {
                    inner.insert(binder.name.clone(), PrimeScope::Fixed);
                }
            }
            varies || block_varies(value, &inner)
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
            let mut varies = false;
            for binder in binders {
                varies |= varies_with_step(&binder.domain, stateful, &inner);
                if let Some(pattern) = &binder.pattern {
                    bind_pattern(pattern, &mut inner);
                } else if binder.name != "_" {
                    inner.insert(binder.name.clone(), PrimeScope::Fixed);
                }
            }
            varies
                || varies_with_step(value, stateful, &inner)
                || predicate
                    .as_deref()
                    .is_some_and(|value| block_varies(value, &inner))
        }
        ExprKind::Quant {
            binder,
            pattern,
            domain,
            value,
            ..
        } => {
            let domain_varies = varies_with_step(domain, stateful, scope);
            let mut inner = scope.clone();
            if let Some(pattern) = pattern {
                bind_pattern(pattern, &mut inner);
            } else if binder != "_" {
                inner.insert(binder.clone(), PrimeScope::Fixed);
            }
            domain_varies || block_varies(value, &inner)
        }
        ExprKind::Lambda(parameters, _, body) => {
            let mut inner = scope.clone();
            for parameter in parameters {
                if parameter.name != "_" {
                    inner.insert(parameter.name.clone(), PrimeScope::Fixed);
                }
            }
            block_varies(body, &inner)
        }
        ExprKind::Case(input, arms) => {
            varies_with_step(input, stateful, scope)
                || arms.iter().any(|(pattern, body)| {
                    let mut inner = scope.clone();
                    bind_pattern(pattern, &mut inner);
                    block_varies(body, &inner)
                })
        }
        ExprKind::Temporal(_, body) => block_varies(body, scope),
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::String(_) | ExprKind::Unreachable(_) => {
            false
        }
    }
}

pub(super) fn first_varying_accessor(
    value: &Expr,
    stateful: &BTreeSet<String>,
    scope: &ScopeMap<PrimeScope>,
) -> Option<Span> {
    match &value.kind {
        ExprKind::Parenthesized(inner) => first_varying_accessor(inner, stateful, scope),
        ExprKind::Index(base, index) => {
            if varies_with_step(index, stateful, scope) {
                Some(index.span.clone())
            } else {
                first_varying_accessor(base, stateful, scope)
            }
        }
        ExprKind::Slice(base, start, stop) => start
            .as_deref()
            .filter(|value| varies_with_step(value, stateful, scope))
            .or_else(|| {
                stop.as_deref()
                    .filter(|value| varies_with_step(value, stateful, scope))
            })
            .map(|value| value.span.clone())
            .or_else(|| first_varying_accessor(base, stateful, scope)),
        ExprKind::Member(base, _) | ExprKind::Position(base, _) => {
            first_varying_accessor(base, stateful, scope)
        }
        _ => None,
    }
}
