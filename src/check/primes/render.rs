use super::*;

pub(super) fn render(value: &Expr) -> String {
    fn child(value: &Expr) -> String {
        let rendered = render(value);
        if matches!(value.kind, ExprKind::Binary(..)) {
            format!("({rendered})")
        } else {
            rendered
        }
    }
    match &value.kind {
        ExprKind::Int(value) => value.clone(),
        ExprKind::Bool(value) => value.to_string(),
        ExprKind::String(value) => format!("{value:?}"),
        ExprKind::Name(value) => value.clone(),
        ExprKind::Prime(value) => format!("{value}'"),
        ExprKind::Parenthesized(value) => render(value),
        ExprKind::After(value) => format!("{}'", child(value)),
        ExprKind::Unary(operator, value) => format!("{operator}{}", child(value)),
        ExprKind::Binary(operator, left, right) => {
            format!("{} {operator} {}", child(left), child(right))
        }
        ExprKind::Call(callee, arguments) => format!(
            "{}({})",
            render(callee),
            arguments.iter().map(render).collect::<Vec<_>>().join(", ")
        ),
        ExprKind::Tuple(values) => format!(
            "({})",
            values.iter().map(render).collect::<Vec<_>>().join(", ")
        ),
        ExprKind::Member(value, field) => format!("{}.{field}", render(value)),
        ExprKind::Position(value, position) => format!("{}.{position}", render(value)),
        ExprKind::Index(value, index) => format!("{}[{}]", render(value), render(index)),
        ExprKind::Slice(value, start, stop) => format!(
            "{}[{}:{}]",
            render(value),
            start.as_deref().map(render).unwrap_or_default(),
            stop.as_deref().map(render).unwrap_or_default()
        ),
        _ => expression_key(value),
    }
}

pub(super) fn list_reads(reads: &[String]) -> String {
    match reads {
        [] => String::new(),
        [read] => read.clone(),
        [left, right] => format!("{left} and {right}"),
        _ => format!(
            "{} and {}",
            reads[..reads.len() - 1].join(", "),
            reads.last().unwrap()
        ),
    }
}

pub(super) fn fresh_let_name(
    top_level_names: &BTreeSet<String>,
    scope: &ScopeMap<PrimeScope>,
) -> String {
    (1..)
        .map(|suffix| {
            if suffix == 1 {
                "i".to_string()
            } else {
                format!("i{suffix}")
            }
        })
        .find(|name| !top_level_names.contains(name) && !scope.contains_key(name))
        .expect("there is always a fresh let name")
}
