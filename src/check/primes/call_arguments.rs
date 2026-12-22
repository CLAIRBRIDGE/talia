use super::*;

pub(super) fn strip_call_argument_primes(value: &mut Expr) {
    match &mut value.kind {
        ExprKind::Prime(name) => value.kind = ExprKind::Name(name.clone()),
        ExprKind::After(inner) => {
            strip_call_argument_primes(inner);
            value.kind = inner.kind.clone();
        }
        ExprKind::Unary(_, value)
        | ExprKind::Parenthesized(value)
        | ExprKind::Member(value, _)
        | ExprKind::Position(value, _) => strip_call_argument_primes(value),
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            strip_call_argument_primes(left);
            strip_call_argument_primes(right);
        }
        ExprKind::Call(callee, arguments) => {
            strip_call_argument_primes(callee);
            for argument in arguments {
                strip_call_argument_primes(argument);
            }
        }
        ExprKind::Tuple(values) => {
            for value in values {
                strip_call_argument_primes(value);
            }
        }
        ExprKind::Record { copy, fields, .. } => {
            if let Some(copy) = copy {
                strip_call_argument_primes(copy);
            }
            for (_, value, _) in fields {
                strip_call_argument_primes(value);
            }
        }
        ExprKind::Slice(value, start, stop) => {
            strip_call_argument_primes(value);
            for value in [start.as_deref_mut(), stop.as_deref_mut()]
                .into_iter()
                .flatten()
            {
                strip_call_argument_primes(value);
            }
        }
        ExprKind::MapLiteral { spread, entries } => {
            if let Some(spread) = spread {
                strip_call_argument_primes(spread);
            }
            for (key, value) in entries {
                strip_call_argument_primes(key);
                strip_call_argument_primes(value);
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
            for binder in binders {
                strip_call_argument_primes(&mut binder.domain);
            }
            for (_, binding) in &mut value.bindings {
                strip_call_argument_primes(binding);
            }
            strip_call_argument_primes(&mut value.value);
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
            for binder in binders {
                strip_call_argument_primes(&mut binder.domain);
            }
            strip_call_argument_primes(value);
            if let Some(predicate) = predicate {
                for (_, binding) in &mut predicate.bindings {
                    strip_call_argument_primes(binding);
                }
                strip_call_argument_primes(&mut predicate.value);
            }
        }
        ExprKind::Quant { domain, value, .. } => {
            strip_call_argument_primes(domain);
            for (_, binding) in &mut value.bindings {
                strip_call_argument_primes(binding);
            }
            strip_call_argument_primes(&mut value.value);
        }
        ExprKind::Lambda(_, _, body) | ExprKind::Temporal(_, body) => {
            for (_, binding) in &mut body.bindings {
                strip_call_argument_primes(binding);
            }
            strip_call_argument_primes(&mut body.value);
        }
        ExprKind::Case(input, arms) => {
            strip_call_argument_primes(input);
            for (_, body) in arms {
                for (_, binding) in &mut body.bindings {
                    strip_call_argument_primes(binding);
                }
                strip_call_argument_primes(&mut body.value);
            }
        }
        ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Unreachable(_)
        | ExprKind::Name(_) => {}
    }
}

pub(super) fn normalize_explicit_call_primes(value: &mut Expr) {
    crate::stack::maybe_grow(|| normalize_explicit_call_primes_inner(value))
}

pub(super) fn normalize_explicit_call_primes_inner(value: &mut Expr) {
    match &mut value.kind {
        ExprKind::Parenthesized(inner) => normalize_explicit_call_primes(inner),
        ExprKind::After(inner) => {
            if let ExprKind::Call(_, arguments) = &mut inner.as_mut().unparenthesized_mut().kind {
                for argument in arguments {
                    strip_call_argument_primes(argument);
                }
            } else {
                normalize_explicit_call_primes(inner);
            }
        }
        ExprKind::Unary(_, value) | ExprKind::Member(value, _) | ExprKind::Position(value, _) => {
            normalize_explicit_call_primes(value)
        }
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            normalize_explicit_call_primes(left);
            normalize_explicit_call_primes(right);
        }
        ExprKind::Call(callee, arguments) => {
            normalize_explicit_call_primes(callee);
            for argument in arguments {
                normalize_explicit_call_primes(argument);
            }
        }
        ExprKind::Tuple(values) => {
            for value in values {
                normalize_explicit_call_primes(value);
            }
        }
        ExprKind::Record { copy, fields, .. } => {
            if let Some(copy) = copy {
                normalize_explicit_call_primes(copy);
            }
            for (_, value, _) in fields {
                normalize_explicit_call_primes(value);
            }
        }
        ExprKind::Slice(value, start, stop) => {
            normalize_explicit_call_primes(value);
            for value in [start.as_deref_mut(), stop.as_deref_mut()]
                .into_iter()
                .flatten()
            {
                normalize_explicit_call_primes(value);
            }
        }
        ExprKind::MapLiteral { spread, entries } => {
            if let Some(spread) = spread {
                normalize_explicit_call_primes(spread);
            }
            for (key, value) in entries {
                normalize_explicit_call_primes(key);
                normalize_explicit_call_primes(value);
            }
        }
        ExprKind::Map { binders, value }
        | ExprKind::SetFilter {
            binders,
            predicate: value,
        } => {
            for binder in binders {
                normalize_explicit_call_primes(&mut binder.domain);
            }
            for (_, binding) in &mut value.bindings {
                normalize_explicit_call_primes(binding);
            }
            normalize_explicit_call_primes(&mut value.value);
        }
        ExprKind::SetMap {
            binders,
            value,
            predicate,
        } => {
            for binder in binders {
                normalize_explicit_call_primes(&mut binder.domain);
            }
            normalize_explicit_call_primes(value);
            if let Some(predicate) = predicate {
                for (_, binding) in &mut predicate.bindings {
                    normalize_explicit_call_primes(binding);
                }
                normalize_explicit_call_primes(&mut predicate.value);
            }
        }
        ExprKind::Quant { domain, value, .. } => {
            normalize_explicit_call_primes(domain);
            for (_, binding) in &mut value.bindings {
                normalize_explicit_call_primes(binding);
            }
            normalize_explicit_call_primes(&mut value.value);
        }
        ExprKind::Lambda(_, _, body) | ExprKind::Temporal(_, body) => {
            for (_, binding) in &mut body.bindings {
                normalize_explicit_call_primes(binding);
            }
            normalize_explicit_call_primes(&mut body.value);
        }
        ExprKind::Case(input, arms) => {
            normalize_explicit_call_primes(input);
            for (_, body) in arms {
                for (_, binding) in &mut body.bindings {
                    normalize_explicit_call_primes(binding);
                }
                normalize_explicit_call_primes(&mut body.value);
            }
        }
        _ => {}
    }
}
