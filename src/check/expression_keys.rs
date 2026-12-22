use super::*;

pub fn call_name(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Name(n) => Some(n.clone()),
        ExprKind::Parenthesized(value) => call_name(value),
        ExprKind::Member(base, n) => Some(format!("{}.{}", call_name(base)?, n)),
        _ => None,
    }
}

pub fn expression_key(e: &Expr) -> String {
    let mut key = String::new();
    write_expression_key(e, &mut key).expect("writing to a String cannot fail");
    key
}

pub(super) fn authored_key(e: &Expr) -> String {
    fn strip(e: &mut Expr) {
        if let ExprKind::Index(base, key) = &e.kind
            && crate::modules::lifted_index(&base.span, &key.span)
        {
            *e = base.as_ref().clone();
        }
        match &mut e.kind {
            ExprKind::Parenthesized(value)
            | ExprKind::After(value)
            | ExprKind::Unary(_, value)
            | ExprKind::Member(value, _) => strip(value),
            ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                strip(left);
                strip(right);
            }
            ExprKind::Call(callee, arguments) => {
                arguments
                    .retain(|argument| !crate::modules::lifted_index(&callee.span, &argument.span));
                strip(callee);
                arguments.iter_mut().for_each(strip);
            }
            _ => {}
        }
    }
    let mut e = e.clone();
    strip(&mut e);
    expression_key(&e)
}

fn write_expression_key(e: &Expr, key: &mut impl std::fmt::Write) -> std::fmt::Result {
    #[cfg(test)]
    tests::count_visit();
    match &e.kind {
        ExprKind::Name(n) | ExprKind::Int(n) => key.write_str(n),
        ExprKind::Prime(n) => write!(key, "{n}'"),
        ExprKind::Parenthesized(value) => write_expression_key(value, key),
        ExprKind::After(value) => {
            write_expression_key(value, key)?;
            key.write_char('\'')
        }
        ExprKind::String(s) => write!(key, "{s:?}"),
        ExprKind::Unary(o, a) => {
            key.write_str(o)?;
            write_expression_key(a, key)
        }
        ExprKind::Binary(o, a, b) => {
            key.write_char('(')?;
            write_expression_key(a, key)?;
            key.write_str(o)?;
            write_expression_key(b, key)?;
            key.write_char(')')
        }
        ExprKind::Call(f, args) => {
            write_expression_key(f, key)?;
            key.write_char('(')?;
            for (index, argument) in args.iter().enumerate() {
                if index != 0 {
                    key.write_char(',')?;
                }
                write_expression_key(argument, key)?;
            }
            key.write_char(')')
        }
        ExprKind::Index(m, k) => {
            write_expression_key(m, key)?;
            key.write_char('[')?;
            write_expression_key(k, key)?;
            key.write_char(']')
        }
        ExprKind::Member(m, field) => {
            write_expression_key(m, key)?;
            write!(key, ".{field}")
        }
        _ => write!(key, "{:?}", e.kind),
    }
}

pub(super) fn stable_option_read(expression: &Expr) -> Option<String> {
    is_stable_option_read(expression).then(|| expression_key(expression))
}

fn is_stable_option_read(expression: &Expr) -> bool {
    #[cfg(test)]
    tests::count_visit();
    match &expression.kind {
        ExprKind::Parenthesized(value) | ExprKind::Member(value, _) => is_stable_option_read(value),
        ExprKind::Name(_) | ExprKind::Int(_) | ExprKind::String(_) | ExprKind::Bool(_) => true,
        ExprKind::Tuple(values) => values.iter().all(is_stable_option_read),
        ExprKind::Index(value, key) => is_stable_option_read(value) && is_stable_option_read(key),
        _ => false,
    }
}

#[cfg(test)]
mod tests;
