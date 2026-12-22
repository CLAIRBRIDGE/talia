use super::*;

pub(super) const GUARD_KEY: &str = "$talia_refinement_guard_";

pub(super) fn guard_key(action: &str) -> String {
    format!("{GUARD_KEY}{action}")
}

pub(super) fn guard_for_statements(
    statements: &[Stmt],
    span: &Span,
    current_index: Option<&str>,
) -> Result<Block> {
    framed_guard_for_statements(statements, span, GUARD_KEY, current_index, None)
}

pub(super) fn framed_guard_for_statements(
    statements: &[Stmt],
    span: &Span,
    prefix: &str,
    current_index: Option<&str>,
    frame: Option<(&BTreeSet<String>, &UpdateTemplates, Option<&StepAccepts>)>,
) -> Result<Block> {
    let mut bindings = Vec::new();
    let mut conditions = Vec::new();
    let mut terminal = None;
    for statement in statements {
        match &statement.kind {
            StmtKind::Require(value) => conditions.push(value.clone()),
            StmtKind::Assert { .. } => {}
            StmtKind::Let(name, value) => bindings.push((name.clone(), value.clone())),
            StmtKind::Next(next) => {
                terminal = Some(match frame {
                    Some((frame, templates, accepts)) => {
                        frame_change_for_updates(next, frame, templates, accepts, &statement.span)?
                    }
                    None => bool_expr(true, &statement.span),
                })
            }
            StmtKind::Invoke(invocation) => {
                let (name, arguments) = match &invocation.kind {
                    ExprKind::Name(name) => (name.clone(), vec![]),
                    ExprKind::Call(callee, arguments) => {
                        let ExprKind::Name(name) = &callee.kind else {
                            return Err(invocation.span.error(
                                "internal error: mapped abstract action group has a non-name call",
                            ));
                        };
                        (name.clone(), arguments.clone())
                    }
                    _ => {
                        return Err(invocation.span.error(
                            "internal error: mapped abstract action group has a non-name call",
                        ));
                    }
                };
                let mut arguments = arguments;
                if let Some(index) = current_index {
                    arguments.insert(
                        0,
                        Expr {
                            kind: ExprKind::Name(index.into()),
                            span: invocation.span.generated(index),
                        },
                    );
                }
                terminal = Some(Expr {
                    kind: ExprKind::Call(
                        Box::new(Expr {
                            kind: ExprKind::Name(format!("{prefix}{name}")),
                            span: invocation
                                .span
                                .generated(format_args!("callee:{prefix}{name}")),
                        }),
                        arguments,
                    ),
                    span: invocation.span.clone(),
                });
            }
            StmtKind::Inline(body) => {
                let nested = framed_guard_for_statements(
                    body,
                    &statement.span,
                    prefix,
                    current_index,
                    frame,
                )?;
                terminal = Some(block_as_expression(nested));
            }
            StmtKind::Choose { binder: None, body } => {
                let alternatives = body
                    .iter()
                    .map(|alternative| {
                        let nested = framed_guard_for_statements(
                            std::slice::from_ref(alternative),
                            &alternative.span,
                            prefix,
                            current_index,
                            frame,
                        )?;
                        Ok(block_as_expression(nested))
                    })
                    .collect::<Result<Vec<_>>>()?;
                terminal = Some(combine_relations("||", alternatives, &statement.span));
            }
            StmtKind::Choose {
                binder: Some((name, pattern, domain, binder_span)),
                body,
            } => {
                let nested = framed_guard_for_statements(
                    body,
                    &statement.span,
                    prefix,
                    current_index,
                    frame,
                )?;
                terminal = Some(Expr {
                    kind: ExprKind::Quant {
                        universal: false,
                        binder: name.clone(),
                        binder_span: binder_span.clone(),
                        pattern: pattern.clone(),
                        domain: Box::new(domain.clone()),
                        value: Box::new(nested),
                        temporal: false,
                    },
                    span: statement.span.clone(),
                });
            }
            StmtKind::Init(_) | StmtKind::Write(_) => {
                return Err(statement
                    .span
                    .error("internal error: unexpected write while building mapped enabledness"));
            }
        }
    }
    conditions.push(terminal.unwrap_or_else(|| bool_expr(false, span)));
    Ok(Block {
        bindings,
        value: combine_relations("&&", conditions, span),
        span: span.clone(),
    })
}

pub(super) fn relation_for_init(
    statements: &[Stmt],
    states: &BTreeSet<String>,
    state_domains: &BTreeMap<String, Expr>,
    span: &Span,
) -> Result<Block> {
    fn sequence(
        statements: &[Stmt],
        states: &BTreeSet<String>,
        state_domains: &BTreeMap<String, Expr>,
        span: &Span,
    ) -> Result<Expr> {
        let mut assigned = BTreeMap::<String, Expr>::new();
        let mut clauses = Vec::new();
        for statement in statements {
            match &statement.kind {
                StmtKind::Init(update) => {
                    let Some(root) = state_root(&update.target) else {
                        return Err(update
                            .span
                            .error("internal error: mapped abstract init has no state root"));
                    };
                    if !states.contains(root) {
                        return Err(update.span.error(format!(
                            "internal error: mapped abstract init targets unknown state {root}"
                        )));
                    }
                    let value = if update.uniform {
                        let domain = state_domains.get(root).ok_or_else(|| {
                            update
                                .span
                                .error("internal error: uniform mapped init targets scalar state")
                        })?;
                        Expr {
                            kind: ExprKind::Map {
                                binders: vec![Binder {
                                    name: "$uniform_key".into(),
                                    span: update.span.clone(),
                                    pattern: None,
                                    domain: domain.clone(),
                                }],
                                value: Box::new(Block {
                                    bindings: vec![],
                                    value: update.value.clone(),
                                    span: update.span.clone(),
                                }),
                            },
                            span: update.span.clone(),
                        }
                    } else {
                        update.value.clone()
                    };
                    assigned.insert(root.into(), value);
                }
                StmtKind::Choose {
                    binder: Some((name, pattern, domain, binder_span)),
                    body,
                } => clauses.push(Expr {
                    kind: ExprKind::Quant {
                        universal: false,
                        binder: name.clone(),
                        binder_span: binder_span.clone(),
                        pattern: pattern.clone(),
                        domain: Box::new(domain.clone()),
                        value: Box::new(Block {
                            bindings: vec![],
                            value: sequence(body, states, state_domains, &statement.span)?,
                            span: statement.span.clone(),
                        }),
                        temporal: false,
                    },
                    span: statement.span.clone(),
                }),
                StmtKind::Choose { binder: None, body } => {
                    let alternatives = body
                        .iter()
                        .map(|item| {
                            sequence(
                                std::slice::from_ref(item),
                                states,
                                state_domains,
                                &item.span,
                            )
                        })
                        .collect::<Result<Vec<_>>>()?;
                    clauses.push(combine_relations("||", alternatives, &statement.span));
                }
                _ => {
                    return Err(statement.span.error(
                        "internal error: mapped abstract init contains an unchecked statement",
                    ));
                }
            }
        }
        clauses.extend(assigned.into_iter().map(|(state, value)| {
            let name = frame_span(span, &state, 0);
            binary_expr(
                "==",
                Expr {
                    kind: ExprKind::Name(state),
                    span: name,
                },
                value,
                span,
            )
        }));
        Ok(combine_relations("&&", clauses, span))
    }
    Ok(Block {
        bindings: vec![],
        value: sequence(statements, states, state_domains, span)?,
        span: span.clone(),
    })
}
