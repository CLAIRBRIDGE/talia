use super::*;

pub(crate) const MAPPED_RANGE_MARKER: &str = "__talia_refinement_range_";

pub(super) fn bool_expr(value: bool, span: &Span) -> Expr {
    Expr {
        kind: ExprKind::Bool(value),
        span: span.clone(),
    }
}

pub(super) fn binary_expr(operator: &str, left: Expr, right: Expr, span: &Span) -> Expr {
    Expr {
        kind: ExprKind::Binary(operator.into(), Box::new(left), Box::new(right)),
        span: span.generated(operator),
    }
}

pub(super) fn frame_span(span: &Span, state: &str, kind: usize) -> Span {
    Span {
        end: span.start,
        ..span.generated(format_args!("frame:{state}:{kind}"))
    }
}

pub(super) fn conditional_expr(condition: Expr, yes: Expr, no: Expr, span: &Span) -> Expr {
    Expr {
        kind: ExprKind::Case(
            Box::new(condition),
            vec![
                (
                    "True".into(),
                    Block {
                        bindings: Vec::new(),
                        value: yes,
                        span: span.clone(),
                    },
                ),
                (
                    "_".into(),
                    Block {
                        bindings: Vec::new(),
                        value: no,
                        span: span.clone(),
                    },
                ),
            ],
        ),
        span: span.clone(),
    }
}

pub(super) fn combine_relations(operator: &str, values: Vec<Expr>, span: &Span) -> Expr {
    values
        .into_iter()
        .reduce(|left, right| binary_expr(operator, left, right, span))
        .unwrap_or_else(|| bool_expr(operator == "&&", span))
}

pub(super) fn block_as_expression(block: Block) -> Expr {
    if block.bindings.is_empty() {
        return block.value;
    }
    let span = block.span.clone();
    Expr {
        kind: ExprKind::Call(
            Box::new(Expr {
                kind: ExprKind::Lambda(Vec::new(), None, Box::new(block)),
                span: span.generated("block"),
            }),
            Vec::new(),
        ),
        span,
    }
}

pub(super) fn state_root(expression: &Expr) -> Option<&str> {
    match &expression.kind {
        ExprKind::Name(name) => Some(name),
        ExprKind::Index(value, _) | ExprKind::Member(value, _) | ExprKind::Position(value, _) => {
            state_root(value)
        }
        _ => None,
    }
}

pub(super) fn indexed_update_value(current: Expr, keys: &[Expr], value: Expr, span: &Span) -> Expr {
    let key = keys.first().expect("indexed update key").clone();
    let next = if keys.len() == 1 {
        value
    } else {
        let nested = Expr {
            kind: ExprKind::Index(Box::new(current.clone()), Box::new(key.clone())),
            span: span.generated(format_args!("read:{}", keys.len())),
        };
        indexed_update_value(nested, &keys[1..], value, span)
    };
    Expr {
        kind: ExprKind::MapLiteral {
            spread: Some(Box::new(current)),
            entries: vec![(key, next)],
        },
        span: span.generated(format_args!("update:{}", keys.len())),
    }
}

pub(super) fn state_index_keys(expression: &Expr, output: &mut Vec<Expr>) -> bool {
    match &expression.kind {
        ExprKind::Name(_) => true,
        ExprKind::Index(base, key) if state_index_keys(base, output) => {
            output.push(key.as_ref().clone());
            true
        }
        _ => false,
    }
}
