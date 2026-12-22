use super::*;

pub(super) fn build_terminal(pair: Pair<'_, Rule>, source: &Source<'_>) -> Result<Parsed> {
    let rule = pair.as_rule();
    let end = pair.as_span().end();
    let span = source.span(pair.as_span());
    let text = pair.as_str();
    match rule {
        Rule::tuple_literal => {
            let values = pair
                .into_inner()
                .map(|part| build(part, source).map(|value| value.expr))
                .collect::<Result<Vec<_>>>()?;
            if values.len() < 2 {
                return Err(
                    span.error("a tuple needs at least two elements; `(value)` is grouping")
                );
            }
            Ok(Parsed {
                expr: Expr {
                    kind: ExprKind::Tuple(values),
                    span,
                },
                end,
                parenthesized: false,
            })
        }
        Rule::parenthesized => {
            let value = build(
                pair.into_inner().next().expect("parenthesized expression"),
                source,
            )?;
            let mut value = value.expr;
            while matches!(value.kind, ExprKind::Parenthesized(_)) {
                let ExprKind::Parenthesized(inner) =
                    std::mem::replace(&mut value.kind, ExprKind::Bool(false))
                else {
                    unreachable!()
                };
                value = *inner;
            }
            Ok(Parsed {
                expr: Expr {
                    kind: ExprKind::Parenthesized(Box::new(value)),
                    span,
                },
                end,
                parenthesized: true,
            })
        }
        Rule::unary => {
            let mut parts = pair.into_inner();
            let operator = parts.next().expect("unary operator");
            let value = build(parts.next().expect("unary operand"), source)?;
            let expr = Expr {
                span: source.through(&span, value.end),
                kind: ExprKind::Unary(operator.as_str().into(), Box::new(value.expr)),
            };
            Ok(Parsed {
                expr,
                end: value.end,
                parenthesized: false,
            })
        }
        Rule::pick_expression => {
            let mut parts = pair.into_inner();
            let keyword = source.span(parts.next().expect("pick keyword").as_span());
            let value = build(parts.next().expect("pick operand"), source)?;
            let namespace = Expr {
                kind: ExprKind::Name("set".into()),
                span: keyword.clone(),
            };
            let callee = Expr {
                kind: ExprKind::Member(Box::new(namespace), "pick".into()),
                span: keyword,
            };
            Ok(Parsed {
                expr: Expr {
                    span: source.through(&span, value.end),
                    kind: ExprKind::Call(Box::new(callee), vec![value.expr]),
                },
                end: value.end,
                parenthesized: false,
            })
        }
        Rule::enabled_expression => {
            let mut parts = pair.into_inner();
            let keyword = source.span(parts.next().expect("enabled keyword").as_span());
            let target = build(parts.next().expect("enabled operand"), source)?;
            let callee = Expr {
                kind: ExprKind::Name("$enabled".into()),
                span: keyword,
            };
            Ok(Parsed {
                expr: Expr {
                    span: source.through(&span, target.end),
                    kind: ExprKind::Call(Box::new(callee), vec![target.expr]),
                },
                end: target.end,
                parenthesized: false,
            })
        }
        Rule::value_quantifier => {
            let mut parts = pair.into_inner();
            let keyword = parts.next().expect("quantifier keyword");
            let value = build(parts.next().expect("quantifier value"), source)?;
            let callee = Expr {
                kind: ExprKind::Name(format!("${}_values", keyword.as_str())),
                span: source.span(keyword.as_span()),
            };
            Ok(Parsed {
                expr: Expr {
                    span: source.through(&span, value.end),
                    kind: ExprKind::Call(Box::new(callee), vec![value.expr]),
                },
                end: value.end,
                parenthesized: false,
            })
        }
        Rule::choose_expression => Err(source
            .span(pair.into_inner().next().expect("choose keyword").as_span())
            .error("`choose` branches; for one fixed value use `pick {x in s | p}`")),
        Rule::postfix => build_postfix(pair, source),
        Rule::unreachable_expression => unreachable::build(pair, source, span, end),
        Rule::number => Ok(Parsed {
            expr: Expr {
                kind: ExprKind::Int(text.into()),
                span,
            },
            end,
            parenthesized: false,
        }),
        Rule::boolean => Ok(Parsed {
            expr: Expr {
                kind: ExprKind::Bool(text == "True"),
                span,
            },
            end,
            parenthesized: false,
        }),
        Rule::reference if is_keyword(text) && !KEYWORD_REFERENCES.contains(&text) => Err(span
            .error(format!(
                "`{text}` is a reserved keyword and cannot be used as a name"
            ))),
        Rule::reference if text.ends_with('\'') && is_keyword(text.trim_end_matches('\'')) => {
            let keyword = text.trim_end_matches('\'');
            Err(span.error(format!(
                "`{keyword}` is a reserved keyword and cannot be used as a name"
            )))
        }
        Rule::reference if text.ends_with('\'') => Ok(Parsed {
            expr: Expr {
                kind: ExprKind::Prime(text.trim_end_matches('\'').into()),
                span,
            },
            end,
            parenthesized: false,
        }),
        Rule::qualified_reference => {
            let primed = text.ends_with('\'');
            let text = text.trim_end_matches('\'');
            let (namespace, member) = text.split_once('.').unwrap();
            Ok(Parsed {
                expr: Expr {
                    kind: if primed {
                        ExprKind::Prime(text.into())
                    } else {
                        ExprKind::Member(
                            Box::new(Expr {
                                kind: ExprKind::Name(namespace.into()),
                                span: source.range(
                                    source.byte_offset(span.start),
                                    source.byte_offset(span.start) + namespace.len(),
                                ),
                            }),
                            member.into(),
                        )
                    },
                    span,
                },
                end,
                parenthesized: false,
            })
        }
        Rule::indexed_primed_reference => {
            let mut parts = pair.into_inner();
            let instance = parts.next().unwrap();
            let index = parts.next().unwrap().into_inner().next().unwrap();
            let member = parts.next().unwrap().into_inner().next().unwrap();
            let name = format!("{}.{}", instance.as_str(), member.as_str());
            Ok(Parsed {
                expr: Expr {
                    kind: ExprKind::Index(
                        Box::new(Expr {
                            kind: ExprKind::Prime(name),
                            span: source
                                .span(instance.as_span())
                                .through(&source.span(member.as_span())),
                        }),
                        Box::new(build(index, source)?.expr),
                    ),
                    span,
                },
                end,
                parenthesized: false,
            })
        }
        Rule::reference | Rule::name => Ok(Parsed {
            expr: Expr {
                kind: ExprKind::Name(text.into()),
                span,
            },
            end,
            parenthesized: false,
        }),
        Rule::string => {
            let mut value = String::new();
            let mut characters = text[1..text.len() - 1].chars();
            while let Some(character) = characters.next() {
                if character != '\\' {
                    value.push(character);
                    continue;
                }
                let escaped = match characters.next().expect("escaped character") {
                    'n' => '\n',
                    'r' => '\r',
                    't' => '\t',
                    '"' => '"',
                    '\\' => '\\',
                    _ => return Err(span.error("unsupported string escape")),
                };
                value.push(escaped);
            }
            Ok(Parsed {
                expr: Expr {
                    kind: ExprKind::String(value),
                    span,
                },
                end,
                parenthesized: false,
            })
        }
        Rule::lambda => {
            let mut parts = pair.into_inner().peekable();
            parts.next();
            let parameters = declarations::optional_parameters(&mut parts, source)?;
            let result = declarations::optional_type(&mut parts, source)?;
            let body = declarations::block(parts.next().unwrap(), source)?;
            Ok(Parsed {
                expr: Expr {
                    kind: ExprKind::Lambda(parameters, result, Box::new(body)),
                    span,
                },
                end,
                parenthesized: false,
            })
        }
        Rule::if_expression => build_if(pair, source, span, end),
        Rule::case_expression => {
            let mut parts = pair.into_inner();
            parts.next();
            let value = build(parts.next().unwrap(), source)?.expr;
            let mut arms = Vec::new();
            for arm in parts {
                let arm_span = source.span(arm.as_span());
                let mut fields = arm.into_inner();
                let pattern = build_pattern(fields.next().unwrap(), source)?;
                let body = fields.next().unwrap();
                let mut block = if body.as_rule() == Rule::expression_block {
                    declarations::block(body, source)?
                } else {
                    let value = build(body, source)?.expr;
                    crate::ast::Block {
                        bindings: Vec::new(),
                        span: value.span.clone(),
                        value,
                    }
                };
                block.span = arm_span;
                arms.push((pattern, block));
            }
            Ok(Parsed {
                expr: Expr {
                    kind: ExprKind::Case(Box::new(value), arms),
                    span,
                },
                end,
                parenthesized: false,
            })
        }
        Rule::temporal_expression => {
            let mut parts = pair.into_inner();
            let operator = parts.next().unwrap().as_str().into();
            let body = declarations::block(parts.next().unwrap(), source)?;
            Ok(Parsed {
                expr: Expr {
                    kind: ExprKind::Temporal(operator, Box::new(body)),
                    span,
                },
                end,
                parenthesized: false,
            })
        }
        Rule::braced_collection | Rule::bracketed_collection => {
            let mut value = build(pair.into_inner().next().unwrap(), source)?;
            value.expr.span = span;
            value.end = end;
            value.parenthesized = false;
            Ok(value)
        }
        Rule::map_comprehension
        | Rule::set_filter
        | Rule::list_filter
        | Rule::finite_quantifier => {
            let mut parts = pair.into_inner();
            let quantifier = if rule == Rule::finite_quantifier {
                parts.next().unwrap().as_str()
            } else {
                ""
            };
            let universal = quantifier == "all";
            let binder_list = parts.next().unwrap();
            let binders = build_binder_list(binder_list, source)?;
            let value = if rule == Rule::finite_quantifier {
                declarations::block(parts.next().unwrap(), source)?
            } else {
                build_pipe_body(parts.next().unwrap(), source)?
            };
            let kind = if matches!(
                rule,
                Rule::map_comprehension | Rule::set_filter | Rule::list_filter
            ) {
                if rule == Rule::map_comprehension {
                    ExprKind::Map {
                        binders,
                        value: Box::new(value),
                    }
                } else if rule == Rule::set_filter {
                    ExprKind::SetFilter {
                        binders,
                        predicate: Box::new(value),
                    }
                } else {
                    ExprKind::ListFilter {
                        binders,
                        predicate: Box::new(value),
                    }
                }
            } else {
                return Ok(nested_quantifier(
                    binders, value, universal, false, span, end,
                ));
            };
            Ok(Parsed {
                expr: Expr { kind, span },
                end,
                parenthesized: false,
            })
        }
        Rule::set_image | Rule::list_image => {
            build_collection_image(pair, source, span, end, rule == Rule::set_image)
        }
        Rule::set_literal | Rule::list_literal => {
            build_sequence_literal(pair, source, span, end, rule == Rule::set_literal)
        }
        Rule::map_literal => build_map_literal(pair, source, span, end),
        _ => unreachable!("non-expression rule: {rule:?}"),
    }
}
