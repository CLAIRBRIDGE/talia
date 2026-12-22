use super::*;

pub(super) fn build_if(
    pair: Pair<'_, Rule>,
    source: &Source<'_>,
    span: crate::ast::Span,
    end: usize,
) -> Result<Parsed> {
    let mut parts = pair.into_inner();
    parts.next();
    let condition = build(parts.next().unwrap(), source)?.expr;
    let yes = declarations::block(parts.next().unwrap(), source)?;
    parts.next();
    let no = parts.next().unwrap();
    let no = if no.as_rule() == Rule::if_expression {
        let parsed = build(no, source)?;
        crate::ast::Block {
            bindings: Vec::new(),
            span: parsed.expr.span.clone(),
            value: parsed.expr,
        }
    } else {
        declarations::block(no, source)?
    };
    Ok(Parsed {
        expr: Expr {
            kind: ExprKind::Case(
                Box::new(condition),
                vec![("True".into(), yes), ("_".into(), no)],
            ),
            span,
        },
        end,
        parenthesized: false,
    })
}

pub(super) fn build_collection_image(
    pair: Pair<'_, Rule>,
    source: &Source<'_>,
    span: crate::ast::Span,
    end: usize,
    set: bool,
) -> Result<Parsed> {
    let mut parts = pair.into_inner();
    let value = Box::new(build(parts.next().unwrap(), source)?.expr);
    parts.next();
    let binders = build_binder_list(parts.next().unwrap(), source)?;
    let predicate = parts
        .next()
        .map(|predicate| build_pipe_body(predicate, source).map(Box::new))
        .transpose()?;
    Ok(Parsed {
        expr: Expr {
            kind: if set {
                ExprKind::SetMap {
                    binders,
                    value,
                    predicate,
                }
            } else {
                ExprKind::ListMap {
                    binders,
                    value,
                    predicate,
                }
            },
            span,
        },
        end,
        parenthesized: false,
    })
}

pub(super) fn build_pipe_body(
    pair: Pair<'_, Rule>,
    source: &Source<'_>,
) -> Result<crate::ast::Block> {
    if pair.as_rule() == Rule::expression_block {
        declarations::block(pair, source)
    } else {
        let value = build(pair, source)?.expr;
        Ok(crate::ast::Block {
            bindings: Vec::new(),
            span: value.span.clone(),
            value,
        })
    }
}

pub(super) fn build_sequence_literal(
    pair: Pair<'_, Rule>,
    source: &Source<'_>,
    span: crate::ast::Span,
    end: usize,
    set: bool,
) -> Result<Parsed> {
    let (namespace, member) = if set { ("set", "of") } else { ("list", "of") };
    let values = pair
        .into_inner()
        .map(|part| build(part, source).map(|value| value.expr))
        .collect::<Result<Vec<_>>>()?;
    let namespace = Expr {
        kind: ExprKind::Name(namespace.into()),
        span: span.clone(),
    };
    let callee = Expr {
        kind: ExprKind::Member(Box::new(namespace), member.into()),
        span: span.clone(),
    };
    Ok(Parsed {
        expr: Expr {
            kind: ExprKind::Call(Box::new(callee), values),
            span,
        },
        end,
        parenthesized: false,
    })
}

pub(super) fn build_map_literal(
    pair: Pair<'_, Rule>,
    source: &Source<'_>,
    span: crate::ast::Span,
    end: usize,
) -> Result<Parsed> {
    let mut spread = None;
    let mut entries = Vec::new();
    for item in pair.into_inner() {
        match item.as_rule() {
            Rule::map_spread => {
                spread = Some(Box::new(
                    build(item.into_inner().next().unwrap(), source)?.expr,
                ));
            }
            Rule::map_entry => {
                let mut parts = item.into_inner();
                let key = build(parts.next().unwrap(), source)?.expr;
                let value = build(parts.next().unwrap(), source)?.expr;
                entries.push((key, value));
            }
            _ => unreachable!("non-map literal item"),
        }
    }
    Ok(Parsed {
        expr: Expr {
            kind: ExprKind::MapLiteral { spread, entries },
            span,
        },
        end,
        parenthesized: false,
    })
}
