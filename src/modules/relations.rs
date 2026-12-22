use super::*;

pub(super) fn relation_for_update_set<'a>(
    updates: impl IntoIterator<Item = &'a Update>,
    states: &BTreeSet<String>,
    span: &Span,
) -> Result<Expr> {
    let mut expected = states
        .iter()
        .map(|state| {
            (
                state.clone(),
                Expr {
                    kind: ExprKind::Name(state.clone()),
                    span: span.generated(format_args!("frame-before:{state}")),
                },
            )
        })
        .collect::<BTreeMap<_, _>>();
    for update in updates {
        let Some(root) = state_root(&update.target) else {
            return Err(update
                .span
                .error("internal error: mapped abstract write has no state root"));
        };
        let Some(current) = expected.get(root).cloned() else {
            return Err(update.span.error(format!(
                "internal error: mapped abstract write targets unknown state {root}"
            )));
        };
        let mut keys = Vec::new();
        let updated = if matches!(update.target.kind, ExprKind::Name(_)) {
            update.value.clone()
        } else if state_index_keys(&update.target, &mut keys) && !keys.is_empty() {
            indexed_update_value(current.clone(), &keys, update.value.clone(), &update.span)
        } else {
            return Err(update
                .span
                .error("internal error: mapped abstract write target must start from state"));
        };
        let value = update.guard.as_ref().map_or(updated.clone(), |guard| {
            conditional_expr(guard.clone(), updated, current, &update.span)
        });
        expected.insert(root.into(), value);
    }
    Ok(combine_relations(
        "&&",
        expected
            .into_iter()
            .map(|(state, value)| {
                let after = frame_span(span, &state, 0);
                binary_expr(
                    "==",
                    Expr {
                        kind: ExprKind::After(Box::new(Expr {
                            kind: ExprKind::Name(state),
                            span: after.clone(),
                        })),
                        span: after,
                    },
                    value,
                    span,
                )
            })
            .collect(),
        span,
    ))
}

pub(super) fn updated_state(root: &str, updates: &[&Update], span: &Span) -> Result<Expr> {
    let mut value = Expr {
        kind: ExprKind::Name(root.into()),
        span: frame_span(span, root, 1),
    };
    for update in updates {
        if state_root(&update.target) != Some(root) {
            continue;
        }
        let mut keys = Vec::new();
        let updated = if matches!(update.target.kind, ExprKind::Name(_)) {
            update.value.clone()
        } else if state_index_keys(&update.target, &mut keys) && !keys.is_empty() {
            indexed_update_value(value.clone(), &keys, update.value.clone(), &update.span)
        } else {
            return Err(update
                .span
                .error("internal error: mapped abstract write target must start from state"));
        };
        value = update.guard.as_ref().map_or(updated.clone(), |guard| {
            conditional_expr(guard.clone(), updated, value.clone(), &update.span)
        });
    }
    Ok(value)
}

pub(super) struct StepAccepts<'a> {
    pub(super) name: &'a str,
    pub(super) index: Option<&'a str>,
    pub(super) states: &'a BTreeSet<String>,
    pub(super) takes_action: bool,
}

pub(super) fn next_values_for_updates(
    next: &Next,
    next_values: &[(String, Param)],
    templates: &UpdateTemplates,
    span: &Span,
) -> Result<Expr> {
    let factors = next_factors(next, templates)?;
    if path_count(&factors) > 1_000
        && let Some(writes) = independent_writes(&factors)
    {
        return factored_next_values(&factors, &writes, next_values, span);
    }
    let paths = factors
        .into_iter()
        .reduce(combine_update_paths)
        .expect("base update factor");
    paths_relation(&paths, span, |parts| {
        let written = parts
            .iter()
            .flat_map(|path| &path.updates)
            .collect::<Vec<_>>();
        let same = next_values
            .iter()
            .map(|(state, parameter)| {
                let wanted = Expr {
                    kind: ExprKind::Name(parameter.name.clone()),
                    span: frame_span(span, state, 5),
                };
                Ok(binary_expr(
                    "==",
                    updated_state(state, &written, span)?,
                    wanted,
                    &frame_span(span, state, 6),
                ))
            })
            .collect::<Result<Vec<_>>>()?;
        Ok(combine_relations("&&", same, span))
    })
}

pub(super) fn frame_change_for_updates(
    next: &Next,
    frame: &BTreeSet<String>,
    templates: &UpdateTemplates,
    accepts: Option<&StepAccepts>,
    span: &Span,
) -> Result<Expr> {
    let factors = next_factors(next, templates)?;
    let count = path_count(&factors);
    if count > 1_000 && independent_writes(&factors).is_some() {
        if accepts.is_none_or(|accepts| accepts.takes_action) {
            return factored_frame_change(&factors, frame, span);
        }
        templates.warnings.borrow_mut().push(crate::check::CheckWarning {
            kind: crate::check::CheckWarningKind::LargeDependentProduct,
            message: format!(
                "the enabled condition of fair action {} expands into {count} paths: the step does not invoke the fair action directly, so each path is tested against the step; its size grows with the product of the update fragments",
                templates.owner.borrow()
            ),
            help: String::new(),
            span: span.clone(),
        });
    }
    let paths = factors
        .into_iter()
        .reduce(combine_update_paths)
        .expect("base update factor");
    paths_relation(&paths, span, |parts| {
        let written = parts
            .iter()
            .flat_map(|path| &path.updates)
            .collect::<Vec<_>>();
        let change = frame_change_of_path(&written, frame, span)?;
        if matches!(change.kind, ExprKind::Bool(false)) {
            return Ok(change);
        }
        let Some(accepts) = accepts else {
            return Ok(change);
        };
        let mut arguments = Vec::new();
        if let Some(index) = accepts.index {
            arguments.push(Expr {
                kind: ExprKind::Name(index.into()),
                span: span.generated(index),
            });
        }
        for state in accepts.states {
            arguments.push(updated_state(state, &written, span)?);
        }
        let call_span = frame_span(span, accepts.name, 7);
        let call = Expr {
            kind: ExprKind::Call(
                Box::new(Expr {
                    kind: ExprKind::Name(accepts.name.to_string()),
                    span: frame_span(span, accepts.name, 8),
                }),
                arguments,
            ),
            span: call_span,
        };
        Ok(combine_relations("&&", vec![change, call], span))
    })
}

pub(super) fn relation_for_updates(
    next: &Next,
    states: &BTreeSet<String>,
    templates: &UpdateTemplates,
    span: &Span,
) -> Result<Expr> {
    let factors = next_factors(next, templates)?;
    if factors.len() > 2
        && factors.iter().any(|paths| paths.count() > 1)
        && let Some(parts) = super::factored_relations::independent(&factors, states)
    {
        let mut relations = Vec::new();
        let mut remaining = states.clone();
        for (factor, written) in factors.iter().zip(parts) {
            for state in &written {
                remaining.remove(state);
            }
            relations.push(relation_for_paths(factor, &written, span)?);
        }
        if !remaining.is_empty() {
            relations.push(relation_for_update_set(
                std::iter::empty(),
                &remaining,
                span,
            )?);
        }
        return Ok(combine_relations("&&", relations, span));
    }
    let paths = factors
        .into_iter()
        .reduce(combine_update_paths)
        .expect("base update factor");
    let count = paths.count();
    if count > 1_000 {
        let fragments = next
            .fragments
            .iter()
            .map(crate::structure::expression_text)
            .collect::<Vec<_>>()
            .join(", ");
        templates.warnings.borrow_mut().push(crate::check::CheckWarning {
            kind: crate::check::CheckWarningKind::LargeDependentProduct,
            message: format!("mapped update {} expands into {count} paths (fragments {fragments}); its size grows with their product", templates.owner.borrow()),
            help: String::new(), span: span.clone(),
        });
    }
    relation_for_paths(&paths, states, span)
}

pub(super) fn relation_for_paths(
    paths: &UpdatePaths,
    states: &BTreeSet<String>,
    span: &Span,
) -> Result<Expr> {
    paths_relation(paths, span, |parts| {
        relation_for_update_set(parts.iter().flat_map(|path| &path.updates), states, span)
    })
}

pub(super) fn paths_relation(
    paths: &UpdatePaths,
    span: &Span,
    leaf: impl Fn(&[&MappedUpdatePath]) -> Result<Expr>,
) -> Result<Expr> {
    let relations = paths
        .iter()
        .map(|parts| {
            let mut value = leaf(&parts)?;
            let mut conditions = parts
                .iter()
                .flat_map(|path| path.conditions.iter().cloned())
                .collect::<Vec<_>>();
            if !conditions.is_empty() {
                conditions.push(value);
                value = combine_relations("&&", conditions, span);
            }
            for (name, pattern, domain, binder_span) in parts
                .iter()
                .flat_map(|path| path.binders.iter().cloned())
                .rev()
            {
                value = Expr {
                    kind: ExprKind::Quant {
                        universal: false,
                        binder: name,
                        binder_span: binder_span.clone(),
                        pattern,
                        domain: Box::new(domain),
                        value: Box::new(Block {
                            bindings: Vec::new(),
                            value,
                            span: binder_span.clone(),
                        }),
                        temporal: false,
                    },
                    span: binder_span,
                };
            }
            Ok(block_as_expression(Block {
                bindings: parts
                    .iter()
                    .flat_map(|path| path.bindings.iter().cloned())
                    .collect(),
                value,
                span: span.clone(),
            }))
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(combine_relations("||", relations, span))
}

pub(super) fn relation_for_statements(
    statements: &[Stmt],
    states: &BTreeSet<String>,
    templates: &UpdateTemplates,
    span: &Span,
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
                terminal = Some(relation_for_updates(
                    next,
                    states,
                    templates,
                    &statement.span,
                )?)
            }
            StmtKind::Invoke(value) => {
                terminal = Some(if matches!(value.kind, ExprKind::Name(_)) {
                    let mut callee = value.clone();
                    callee.span = value.span.generated("callee");
                    Expr {
                        kind: ExprKind::Call(Box::new(callee), vec![]),
                        span: value.span.clone(),
                    }
                } else {
                    value.clone()
                })
            }
            StmtKind::Inline(body) => {
                let nested = relation_for_statements(body, states, templates, &statement.span)?;
                terminal = Some(block_as_expression(nested));
            }
            StmtKind::Choose { binder: None, body } => {
                let mut alternatives = Vec::new();
                for alternative in body {
                    let nested = relation_for_statements(
                        std::slice::from_ref(alternative),
                        states,
                        templates,
                        &alternative.span,
                    )?;
                    alternatives.push(block_as_expression(nested));
                }
                terminal = Some(combine_relations("||", alternatives, &statement.span));
            }
            StmtKind::Choose {
                binder: Some((name, pattern, domain, binder_span)),
                body,
            } => {
                let nested = relation_for_statements(body, states, templates, &statement.span)?;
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
                return Err(statement.span.error(
                    "internal error: unexpected write while building a mapped action predicate",
                ));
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
