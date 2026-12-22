use super::*;

pub(super) fn build_pattern(
    pair: Pair<'_, Rule>,
    source: &Source<'_>,
) -> Result<crate::ast::Pattern> {
    let part = pair.into_inner().next().expect("case pattern");
    build_pattern_part(part, source)
}

pub(in crate::parser) fn build_binder(
    pair: Pair<'_, Rule>,
    source: &Source<'_>,
) -> Result<(String, crate::ast::Span, Option<crate::ast::Pattern>)> {
    let part = pair.into_inner().next().expect("binder pattern");
    let span = source.first_token(part.as_span());
    if part.as_rule() == Rule::name {
        let name = part.as_str().to_string();
        let pattern = crate::ast::Pattern::names_constructor(&name)
            .then(|| crate::ast::Pattern::Name(name.clone()));
        return Ok((name, span, pattern));
    }
    let pattern = build_pattern_part(part, source)?;
    Ok((pattern.constructor_name().into(), span, Some(pattern)))
}

pub(in crate::parser) fn build_binder_list(
    pair: Pair<'_, Rule>,
    source: &Source<'_>,
) -> Result<Vec<Binder>> {
    debug_assert_eq!(pair.as_rule(), Rule::binder_list);
    let mut binders = Vec::new();
    for group in pair.into_inner() {
        debug_assert_eq!(group.as_rule(), Rule::binder_group);
        let mut parts = group.into_inner().collect::<Vec<_>>();
        let domain = build(parts.pop().expect("binder domain"), source)?.expr;
        let keyword = parts.pop().expect("in keyword");
        debug_assert_eq!(keyword.as_rule(), Rule::kw_in);
        for pattern in parts {
            let (name, span, pattern) = build_binder(pattern, source)?;
            binders.push(Binder {
                name,
                span,
                pattern,
                domain: domain.clone(),
            });
        }
    }
    Ok(binders)
}

pub(super) fn nested_quantifier(
    binders: Vec<Binder>,
    value: Block,
    universal: bool,
    temporal: bool,
    span: crate::ast::Span,
    end: usize,
) -> Parsed {
    let mut value = Some(value);
    let mut binders = binders.into_iter().rev().peekable();
    let mut outer = None;
    while let Some(Binder {
        name,
        span: binder_span,
        pattern,
        domain,
    }) = binders.next()
    {
        let expression = Expr {
            kind: ExprKind::Quant {
                universal,
                binder: name,
                binder_span,
                pattern,
                domain: Box::new(domain),
                value: Box::new(value.take().expect("quantifier body")),
                temporal,
            },
            span: span.clone(),
        };
        if binders.peek().is_some() {
            value = Some(Block {
                bindings: Vec::new(),
                span: span.clone(),
                value: expression,
            });
        } else {
            outer = Some(expression);
        }
    }
    Parsed {
        expr: outer.expect("binder list is nonempty"),
        end,
        parenthesized: false,
    }
}

pub(super) fn build_pattern_part(
    part: Pair<'_, Rule>,
    source: &Source<'_>,
) -> Result<crate::ast::Pattern> {
    if matches!(part.as_rule(), Rule::pattern | Rule::binder_pattern) {
        return build_pattern_part(part.into_inner().next().expect("pattern value"), source);
    }
    if part.as_rule() == Rule::word {
        return Ok(crate::ast::Pattern::Name(part.as_str().into()));
    }
    if part.as_rule() == Rule::tuple_pattern {
        let span = source.span(part.as_span());
        let values = part
            .into_inner()
            .map(|value| build_pattern_part(value, source))
            .collect::<Result<Vec<_>>>()?;
        if values.len() < 2 {
            return Err(span.error("a tuple pattern needs at least two elements"));
        }
        return Ok(crate::ast::Pattern::Tuple(values));
    }
    debug_assert_eq!(part.as_rule(), Rule::constructor_pattern);
    let mut parts = part.into_inner();
    let name = parts.next().expect("pattern constructor").as_str().into();
    let mut fields = Vec::new();
    let mut rest = false;
    for item in parts {
        match item.as_rule() {
            Rule::pattern_field => {
                if rest {
                    return Err(source
                        .span(item.as_span())
                        .error("`..` must be the last item in a constructor pattern"));
                }
                let mut field = item.into_inner();
                let name = field.next().unwrap();
                let binding = field.next();
                fields.push(crate::ast::PatternField {
                    name: name.as_str().into(),
                    named: binding.is_some(),
                    binding: binding
                        .map_or_else(|| name.as_str().into(), |value| value.as_str().into()),
                    span: source.span(name.as_span()),
                });
            }
            Rule::pattern_rest => {
                if rest {
                    return Err(source
                        .span(item.as_span())
                        .error("`..` may appear only once in a constructor pattern"));
                }
                rest = true;
            }
            _ => unreachable!("non-pattern item"),
        }
    }
    Ok(crate::ast::Pattern::Constructor { name, fields, rest })
}
