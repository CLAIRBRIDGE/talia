use super::*;

pub(super) fn build_binary(pair: Pair<'_, Rule>, source: &Source<'_>) -> Result<Parsed> {
    let comparison = pair.as_rule() == Rule::comparison;
    let mut parts = pair.into_inner();
    let first = parts.next().expect("first operand");
    let Some(operator) = parts.next() else {
        return build(first, source);
    };
    fold_binary_chain(first, operator, parts, comparison, source)
}

pub(super) fn fold_binary_chain<'a>(
    first: Pair<'a, Rule>,
    mut operator: Pair<'a, Rule>,
    mut parts: Pairs<'a, Rule>,
    comparison: bool,
    source: &Source<'_>,
) -> Result<Parsed> {
    let mut left = build(first, source)?;
    let mut compared = false;
    loop {
        if comparison && compared {
            return Err(source
                .span(operator.as_span())
                .error("comparisons cannot be chained; write a == b && b == c, or (a == b) == c"));
        }
        compared = comparison;
        let right = build(parts.next().expect("right operand"), source)?;
        let current = operator.as_str();
        if current == "=>"
            && let ExprKind::Binary(previous, first, second) = &left.expr.kind
            && previous == "=>"
        {
            let first = crate::structure::expression_text(first);
            let second = crate::structure::expression_text(second);
            let third = crate::structure::expression_text(&right.expr);
            return Err(source.span(operator.as_span()).error(format!(
                "{first} => {second} => {third} is ambiguous; write {first} => ({second} => {third}) or ({first} => {second}) => {third}"
            )));
        }
        let span = source.through(&left.expr.span, right.end);
        left = Parsed {
            end: right.end,
            expr: Expr {
                span,
                kind: ExprKind::Binary(current.into(), Box::new(left.expr), Box::new(right.expr)),
            },
            parenthesized: false,
        };
        let Some(next_operator) = parts.next() else {
            break;
        };
        operator = next_operator;
    }
    let operator = match &left.expr.kind {
        ExprKind::Binary(operator, _, _) if matches!(operator.as_str(), "&&" | "||" | "+") => {
            Some(operator.clone())
        }
        _ => None,
    };
    if let Some(operator) = operator {
        left.expr = balance_associative(left.expr, &operator, source);
    }
    Ok(left)
}

pub(super) fn balance_associative(expression: Expr, operator: &str, source: &Source<'_>) -> Expr {
    let mut pending = vec![expression];
    let mut operands = Vec::new();
    while let Some(mut expression) = pending.pop() {
        match std::mem::replace(&mut expression.kind, ExprKind::Bool(false)) {
            ExprKind::Binary(candidate, left, right) if candidate == operator => {
                pending.push(*right);
                pending.push(*left);
            }
            kind => {
                expression.kind = kind;
                operands.push(expression);
            }
        }
    }

    while operands.len() > 1 {
        let mut combined = Vec::with_capacity(operands.len().div_ceil(2));
        let mut pairs = operands.into_iter();
        while let Some(left) = pairs.next() {
            combined.push(match pairs.next() {
                Some(right) => Expr {
                    span: source.through(&left.span, source.byte_offset(right.span.end)),
                    kind: ExprKind::Binary(operator.into(), Box::new(left), Box::new(right)),
                },
                None => left,
            });
        }
        operands = combined;
    }
    operands.pop().unwrap()
}

pub(super) fn build_postfix(pair: Pair<'_, Rule>, source: &Source<'_>) -> Result<Parsed> {
    let mut parts = pair.into_inner();
    let mut value = build(parts.next().expect("primary"), source)?;
    for suffix in parts {
        let end = suffix.as_span().end();
        let span = source.through(&value.expr.span, end);
        let kind = match suffix.as_rule() {
            Rule::arguments => {
                let arguments = suffix
                    .into_inner()
                    .map(|part| build(part, source).map(|value| value.expr))
                    .collect::<Result<Vec<_>>>()?;
                ExprKind::Call(Box::new(value.expr), arguments)
            }
            Rule::record_arguments => {
                let mut copy = None;
                let mut fields = Vec::new();
                let mut has_record_syntax = false;
                for item in suffix.into_inner() {
                    match item.as_rule() {
                        Rule::copy_argument => {
                            has_record_syntax = true;
                            let expression = build(item.into_inner().next().unwrap(), source)?.expr;
                            if copy.replace(Box::new(expression)).is_some() {
                                return Err(span.error("record copy source may appear only once"));
                            }
                        }
                        Rule::record_field => {
                            has_record_syntax = true;
                            let mut parts = item.into_inner();
                            let name = parts.next().unwrap();
                            let field_span = source.span(name.as_span());
                            let expression = build(parts.next().unwrap(), source)?.expr;
                            fields.push((name.as_str().into(), expression, field_span));
                        }
                        Rule::record_pun => {
                            let field_span = source.span(item.as_span());
                            let name = item.as_str().to_string();
                            fields.push((
                                name.clone(),
                                Expr {
                                    kind: ExprKind::Name(name),
                                    span: field_span.clone(),
                                },
                                field_span,
                            ));
                        }
                        _ => unreachable!("non-record argument"),
                    }
                }
                if has_record_syntax {
                    let ExprKind::Name(constructor) = &value.expr.kind else {
                        return Err(value
                            .expr
                            .span
                            .error("record construction needs a named constructor"));
                    };
                    ExprKind::Record {
                        constructor: constructor.clone(),
                        copy,
                        fields,
                    }
                } else {
                    ExprKind::Call(
                        Box::new(value.expr.clone()),
                        fields.into_iter().map(|(_, value, _)| value).collect(),
                    )
                }
            }
            Rule::index_suffix => {
                let key = build(suffix.into_inner().next().expect("index key"), source)?.expr;
                ExprKind::Index(Box::new(value.expr), Box::new(key))
            }
            Rule::slice_both => {
                let mut parts = suffix.into_inner();
                let start = Box::new(build(parts.next().unwrap(), source)?.expr);
                let stop = Box::new(build(parts.next().unwrap(), source)?.expr);
                ExprKind::Slice(Box::new(value.expr), Some(start), Some(stop))
            }
            Rule::slice_from => {
                let start = Box::new(build(suffix.into_inner().next().unwrap(), source)?.expr);
                ExprKind::Slice(Box::new(value.expr), Some(start), None)
            }
            Rule::slice_to => {
                let stop = Box::new(build(suffix.into_inner().next().unwrap(), source)?.expr);
                ExprKind::Slice(Box::new(value.expr), None, Some(stop))
            }
            Rule::slice_all => ExprKind::Slice(Box::new(value.expr), None, None),
            Rule::member_suffix => {
                let name = suffix
                    .into_inner()
                    .next()
                    .expect("member name")
                    .as_str()
                    .into();
                ExprKind::Member(Box::new(value.expr), name)
            }
            Rule::position_suffix => {
                let position = suffix
                    .into_inner()
                    .next()
                    .expect("tuple position")
                    .as_str()
                    .parse()
                    .map_err(|_| span.error("tuple position is too large"))?;
                ExprKind::Position(Box::new(value.expr), position)
            }
            Rule::prime => ExprKind::After(Box::new(value.expr)),
            _ => unreachable!("non-postfix rule"),
        };
        value = Parsed {
            expr: Expr { kind, span },
            end,
            parenthesized: false,
        };
    }
    Ok(value)
}

pub fn target(pair: Pair<'_, Rule>, source: &Source<'_>) -> Result<Expr> {
    let pair_span = pair.as_span();
    let authored = pair.as_str().trim_end().to_string();
    let end = pair_span.start() + authored.len();
    let mut parts = pair.into_inner();
    let target = parts.next().expect("target name");
    let target_span = source.span(target.as_span());
    let name = if let Some((namespace, member)) = target.as_str().split_once('.') {
        let namespace_start = source.byte_offset(target_span.start);
        let namespace_end = namespace_start + namespace.len();
        Expr {
            span: target_span.clone(),
            kind: ExprKind::Member(
                Box::new(Expr {
                    kind: ExprKind::Name(namespace.into()),
                    span: source.range(namespace_start, namespace_end),
                }),
                member.into(),
            ),
        }
    } else {
        Expr {
            kind: ExprKind::Name(target.as_str().into()),
            span: target_span,
        }
    };
    let mut value = name;
    let mut saw_index = false;
    let mut root_prime = false;
    for part in parts {
        if part.as_rule() == Rule::prime {
            if !saw_index && !root_prime {
                root_prime = true;
                continue;
            }
            let suffix = authored
                .replace([' ', '\t', '\r', '\n'], "")
                .replace('\'', "");
            let written = format!("{}'{}", target.as_str(), &suffix[target.as_str().len()..]);
            return Err(source.span(part.as_span()).error(format!(
                "an indexed write primes the state name; write {written}"
            )));
        }
        saw_index = true;
        let key = build(part, source)?.expr;
        value = Expr {
            span: source.through(&value.span, source.byte_offset(key.span.end) + 1),
            kind: ExprKind::Index(Box::new(value), Box::new(key)),
        };
    }
    value.span = source.through(&value.span, end);
    Ok(value)
}
