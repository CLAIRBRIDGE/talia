use super::*;

pub(super) fn next(pair: Pair<'_, Rule>, source: &Source<'_>) -> Result<Next> {
    let mut result = Next {
        updates: vec![],
        authored_updates: vec![],
        fragments: vec![],
        conditional: false,
    };
    for item in pair.into_inner() {
        match item.as_rule() {
            Rule::derived_statement => {
                return Err(source
                    .first_token(item.as_span())
                    .error("derived declarations are top level; inside a block, use let"));
            }
            Rule::update => {
                let update = update(item, source, false)?;
                result.authored_updates.push(authored_write(&update));
                result.updates.push(update);
            }
            Rule::next_if => {
                let conditional = next_if(item, source)?;
                result.conditional = true;
                result.updates.extend(conditional.updates);
                result.authored_updates.extend(conditional.authored);
            }
            Rule::next_statement => {
                return Err(source
                    .first_token(item.as_span())
                    .error("next cannot contain another next; write the updates directly"));
            }
            Rule::fragment_application => {
                let span = source.span(item.as_span());
                let expression =
                    expressions::build(item.into_inner().next().unwrap(), source)?.expr;
                if !matches!(expression.kind, ExprKind::Call(..)) {
                    return Err(span.error("next accepts assignments or update calls"));
                }
                result.fragments.push(expression);
            }
            _ => unreachable!("non-next item: {:?}", item.as_rule()),
        }
    }
    Ok(result)
}

pub(super) fn target_key(update: &Update, source: &Source<'_>) -> String {
    source
        .text(&update.target.span)
        .chars()
        .filter(|character| !character.is_whitespace() && *character != '\'')
        .collect()
}

pub(super) fn authored_write(update: &Update) -> AuthoredWrite {
    let mut root = &update.target;
    while let ExprKind::Index(source, _) = &root.kind {
        root = source;
    }
    let target = root.span.clone();
    AuthoredWrite {
        target,
        primed: update.primed,
    }
}

pub(super) fn old_target(target: &Expr) -> Expr {
    target.clone()
}

pub(super) fn if_value(condition: Expr, yes: Expr, no: Expr) -> Expr {
    let span = condition.span.through(&no.span);
    Expr {
        kind: ExprKind::Case(
            Box::new(condition),
            vec![
                (
                    "True".into(),
                    Block {
                        bindings: Vec::new(),
                        span: yes.span.clone(),
                        value: yes,
                    },
                ),
                (
                    "_".into(),
                    Block {
                        bindings: Vec::new(),
                        span: no.span.clone(),
                        value: no,
                    },
                ),
            ],
        ),
        span,
    }
}

pub(super) fn bool_value(value: bool, span: &Span) -> Expr {
    Expr {
        kind: ExprKind::Bool(value),
        span: span.clone(),
    }
}

pub(super) fn guarded_and(left: Expr, right: Expr) -> Expr {
    if matches!(left.kind, ExprKind::Bool(true)) {
        return right;
    }
    if matches!(right.kind, ExprKind::Bool(true)) {
        return left;
    }
    and(left, right)
}

pub(super) fn guarded_or(left: Expr, right: Expr) -> Expr {
    if matches!(left.kind, ExprKind::Bool(false)) {
        return right;
    }
    if matches!(right.kind, ExprKind::Bool(false)) {
        return left;
    }
    let span = left.span.through(&right.span);
    Expr {
        kind: ExprKind::Binary("||".into(), Box::new(left), Box::new(right)),
        span,
    }
}

pub(super) struct ParsedNextIf {
    updates: Vec<Update>,
    authored: Vec<AuthoredWrite>,
}

pub(super) fn next_if(pair: Pair<'_, Rule>, source: &Source<'_>) -> Result<ParsedNextIf> {
    let mut parts = pair.into_inner();
    parts.next();
    let condition = expressions::build(parts.next().unwrap(), source)?.expr;
    let yes = next_write_updates(parts.next().unwrap(), source)?;
    let (no, mut authored) = if parts.next().is_some() {
        let branch = parts.next().unwrap();
        if branch.as_rule() == Rule::next_if {
            let parsed = next_if(branch, source)?;
            (parsed.updates, parsed.authored)
        } else {
            let updates = next_write_updates(branch, source)?;
            let authored = updates.iter().map(authored_write).collect();
            (updates, authored)
        }
    } else {
        (Vec::new(), Vec::new())
    };
    authored.splice(0..0, yes.iter().map(authored_write));
    let mut indexed =
        std::collections::BTreeMap::<String, (Option<&Update>, Option<&Update>)>::new();
    for update in &yes {
        let slot = &mut indexed.entry(target_key(update, source)).or_default().0;
        fill_slot(slot, update)?;
    }
    for update in &no {
        let slot = &mut indexed.entry(target_key(update, source)).or_default().1;
        fill_slot(slot, update)?;
    }
    let mut output = Vec::new();
    for (yes_update, no_update) in indexed.into_values() {
        let template = yes_update.or(no_update).unwrap();
        let yes_value = yes_update
            .map(|update| update.value.clone())
            .unwrap_or_else(|| old_target(&template.target));
        let no_value = no_update
            .map(|update| update.value.clone())
            .unwrap_or_else(|| old_target(&template.target));
        let active = |update: Option<&Update>| {
            update
                .map(|update| {
                    update
                        .guard
                        .clone()
                        .unwrap_or_else(|| bool_value(true, &condition.span))
                })
                .unwrap_or_else(|| bool_value(false, &condition.span))
        };
        let yes_active = guarded_and(condition.clone(), active(yes_update));
        let no_active = guarded_and(not(condition.clone()), active(no_update));
        let guard = guarded_or(yes_active, no_active);
        output.push(Update {
            target: template.target.clone(),
            value: if_value(condition.clone(), yes_value, no_value),
            guard: (!matches!(guard.kind, ExprKind::Bool(true))).then_some(guard),
            uniform: false,
            primed: template.primed,
            span: template.span.clone(),
        });
    }
    Ok(ParsedNextIf {
        updates: output,
        authored,
    })
}

fn fill_slot<'a>(slot: &mut Option<&'a Update>, update: &'a Update) -> Result<()> {
    if let Some(first) = slot {
        let mut root = &update.target;
        while let ExprKind::Index(inner, _) = &root.kind {
            root = inner;
        }
        let name = match &root.kind {
            ExprKind::Name(name) => name.clone(),
            _ => return Err(update.span.error("unsupported update target")),
        };
        return Err(update.span.error(format!(
            "overlapping updates to {name}; first write at {}:{}:{}",
            first.span.file, first.span.line, first.span.column
        )));
    }
    *slot = Some(update);
    Ok(())
}

pub(super) fn next_write_updates(pair: Pair<'_, Rule>, source: &Source<'_>) -> Result<Vec<Update>> {
    pair.into_inner()
        .map(|pair| update(pair, source, false))
        .collect()
}

pub fn updates(pair: Pair<'_, Rule>, source: &Source<'_>, initial: bool) -> Result<Vec<Update>> {
    pair.into_inner()
        .map(|item| update(item, source, initial))
        .collect()
}

pub(super) fn update(pair: Pair<'_, Rule>, source: &Source<'_>, initial: bool) -> Result<Update> {
    let mut parts = pair.into_inner();
    let target_pair = parts.next().unwrap();
    let primed = target_pair
        .clone()
        .into_inner()
        .any(|part| part.as_rule() == Rule::prime);
    let target = expressions::target(target_pair, source)?;
    let uniform = initial && parts.next().expect("assignment operator").as_str() == "|->";
    let value = expressions::build(parts.next().unwrap(), source)?.expr;
    let mut root = &target;
    while let ExprKind::Index(source, _) = &root.kind {
        root = source;
    }
    let span = root.span.clone();
    Ok(Update {
        target,
        value,
        guard: None,
        uniform,
        primed,
        span,
    })
}
