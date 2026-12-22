use super::*;

pub const TEMPORAL_STEP_PLACEMENT: &str = "temporal properties read a step only in always { eventually { ... } } or eventually { always { ... } }; a property about every step is an invariant that reads x'";

pub(crate) fn temporal_step_form<'a>(
    expression: &'a Expr,
    actions: &BTreeSet<&str>,
    bound: &Bound,
) -> Option<&'a Block> {
    let ExprKind::Temporal(outer, body) = &expression.kind else {
        return None;
    };
    let ExprKind::Temporal(inner, step) = &body.value.kind else {
        return None;
    };
    (outer != inner
        && body.bindings.is_empty()
        && (block_reads_after(step) || block_reads_action_bound(step, actions, &mut bound.clone())))
    .then_some(step.as_ref())
}

pub(super) fn stepful_temporal_properties(
    decls: &[Decl],
    actions: &BTreeSet<&str>,
) -> BTreeSet<String> {
    let candidates = decls
        .iter()
        .filter_map(|d| match &d.kind {
            DeclKind::Property(kind, _) if kind == "temporal" => Some(d.name.clone()),
            _ => None,
        })
        .collect::<BTreeSet<_>>();
    let mut reverse = BTreeMap::<String, Vec<String>>::new();
    let mut stepful = BTreeSet::new();
    for declaration in decls {
        let DeclKind::Property(kind, body) = &declaration.kind else {
            continue;
        };
        if kind != "temporal" {
            continue;
        }
        let mut found = |_: &Span, form: Option<(&str, &str)>, name: Option<&str>, _: bool| {
            if form.is_some() {
                stepful.insert(declaration.name.clone());
            }
            if let Some(name) = name {
                reverse
                    .entry(name.to_owned())
                    .or_default()
                    .push(declaration.name.clone());
            }
        };
        visit_temporal_block(
            body,
            actions,
            &candidates,
            &mut Bound::default(),
            &mut found,
        );
    }
    let mut pending = std::collections::VecDeque::from_iter(stepful.iter().cloned());
    while let Some(name) = pending.pop_front() {
        for dependent in reverse.get(&name).into_iter().flatten() {
            if stepful.insert(dependent.clone()) {
                pending.push_back(dependent.clone());
            }
        }
    }
    stepful
}

type FoundStep<'f> = dyn FnMut(&Span, Option<(&str, &str)>, Option<&str>, bool) + 'f;

fn visit_temporal_block(
    block: &Block,
    actions: &BTreeSet<&str>,
    stepful: &BTreeSet<String>,
    bound: &mut Bound,
    found: &mut FoundStep,
) {
    visit_block_steps(block, actions, stepful, 0, false, bound, found);
}

fn visit_block_steps(
    block: &Block,
    actions: &BTreeSet<&str>,
    stepful: &BTreeSet<String>,
    depth: usize,
    argument: bool,
    bound: &mut Bound,
    found: &mut FoundStep,
) {
    let mark = bound.mark();
    for (name, value) in &block.bindings {
        visit_temporal_steps(value, actions, stepful, depth, argument, bound, found);
        bound.bind(name);
    }
    visit_temporal_steps(
        &block.value,
        actions,
        stepful,
        depth,
        argument,
        bound,
        found,
    );
    bound.release(mark);
}

pub(super) fn visit_temporal_steps(
    expression: &Expr,
    actions: &BTreeSet<&str>,
    stepful: &BTreeSet<String>,
    depth: usize,
    argument: bool,
    bound: &mut Bound,
    found: &mut FoundStep,
) {
    let nested = depth > 0 || argument;
    if temporal_step_form(expression, actions, bound).is_some() {
        if let ExprKind::Temporal(outer, body) = &expression.kind
            && let ExprKind::Temporal(inner, _) = &body.value.kind
        {
            found(&expression.span, Some((outer, inner)), None, nested);
        }
        return;
    }
    match &expression.kind {
        ExprKind::Temporal(_, body) => {
            visit_block_steps(body, actions, stepful, depth + 1, argument, bound, found)
        }
        ExprKind::Name(name) if stepful.contains(name) && !bound.contains(name) => {
            found(&expression.span, None, Some(name), nested)
        }
        ExprKind::Call(callee, arguments) => {
            visit_temporal_steps(callee, actions, stepful, depth, argument, bound, found);
            for value in arguments {
                visit_temporal_steps(value, actions, stepful, depth, true, bound, found);
            }
        }
        ExprKind::Unary(_, value) | ExprKind::Parenthesized(value) => {
            visit_temporal_steps(value, actions, stepful, depth, argument, bound, found)
        }
        ExprKind::Binary(_, left, right) => {
            visit_temporal_steps(left, actions, stepful, depth, argument, bound, found);
            visit_temporal_steps(right, actions, stepful, depth, argument, bound, found);
        }
        ExprKind::Quant {
            binder,
            pattern,
            domain,
            value,
            ..
        } => {
            visit_temporal_steps(domain, actions, stepful, depth, argument, bound, found);
            let mark = bound.mark();
            bound.bind_binder(binder, pattern.as_ref());
            visit_block_steps(value, actions, stepful, depth, argument, bound, found);
            bound.release(mark);
        }
        ExprKind::Case(value, arms) => {
            visit_temporal_steps(value, actions, stepful, depth, argument, bound, found);
            for (pattern, body) in arms {
                let mark = bound.mark();
                bound.bind_pattern(pattern);
                visit_block_steps(body, actions, stepful, depth, argument, bound, found);
                bound.release(mark);
            }
        }
        _ => {}
    }
}

pub(super) fn validate_temporal_steps(
    body: &Block,
    actions: &BTreeSet<&str>,
    stepful: &BTreeSet<String>,
) -> Result<()> {
    let mut error = None;
    let mut found = |span: &Span, form: Option<(&str, &str)>, name: Option<&str>, nested: bool| {
        if nested && error.is_none() {
            let subject = match (form, name) {
                (Some((outer, inner)), _) => format!("{outer} {{ {inner} {{ ... }} }} over a step"),
                (None, Some(name)) => format!("{name} reads a step, so it"),
                (None, None) => unreachable!("a step form or a stepful property name"),
            };
            error = Some(span.error(format!(
                "{subject} must be at the top of the temporal property, not inside always, eventually or a call"
            )));
        }
    };
    visit_temporal_block(body, actions, stepful, &mut Bound::default(), &mut found);
    error.map_or(Ok(()), Err)
}

pub(crate) fn temporal_step_spans(steps: &BTreeSet<String>, body: &Block) -> Vec<Span> {
    let actions = steps.iter().map(String::as_str).collect::<BTreeSet<_>>();
    let mut spans = Vec::new();
    let mut found = |span: &Span, form: Option<(&str, &str)>, _: Option<&str>, _: bool| {
        if form.is_some() {
            spans.push(span.clone());
        }
    };
    let none = BTreeSet::new();
    visit_temporal_block(body, &actions, &none, &mut Bound::default(), &mut found);
    spans
}

pub(crate) fn block_reads_after(block: &Block) -> bool {
    block
        .bindings
        .iter()
        .any(|(_, expression)| expr_reads_after(expression))
        || expr_reads_after(&block.value)
}

pub(crate) fn block_is_step_invariant(model: &Checked, block: &Block) -> bool {
    block_reads_after(block)
        || with_step_names(model, |steps| {
            block_reads_action_outside_enabled(block, steps)
        })
}

pub(crate) fn expr_tests_action(model: &Checked, expression: &Expr) -> bool {
    with_step_names(model, |steps| {
        expr_reads_action_outside_enabled(expression, steps)
    })
}

fn with_step_names<R>(model: &Checked, f: impl FnOnce(&BTreeSet<&str>) -> R) -> R {
    let steps = step_names(&model.declarations, &model.names);
    f(&steps.iter().map(String::as_str).collect())
}

pub(crate) fn block_reads_action_outside_enabled(block: &Block, actions: &BTreeSet<&str>) -> bool {
    block_reads_action_bound(block, actions, &mut Bound::default())
}

fn expr_reads_action_outside_enabled(expression: &Expr, actions: &BTreeSet<&str>) -> bool {
    expr_reads_action_bound(expression, actions, &mut Bound::default())
}

fn action_read<'a>(
    actions: &'a BTreeSet<&str>,
    found: &'a mut bool,
) -> impl FnMut(&Expr, &Bound) -> bool + 'a {
    move |part, bound| {
        if *found {
            return false;
        }
        if let ExprKind::Call(callee, _) = &part.kind
            && matches!(&callee.kind, ExprKind::Name(name) if name == "$enabled")
        {
            return false;
        }
        *found = scoped::free_name(part, bound).is_some_and(|name| actions.contains(name));
        !*found
    }
}

pub(crate) fn block_reads_action_bound(
    block: &Block,
    actions: &BTreeSet<&str>,
    bound: &mut Bound,
) -> bool {
    let mut found = false;
    scoped::walk_block(block, bound, &mut action_read(actions, &mut found));
    found
}

pub(crate) fn expr_reads_action_bound(
    expression: &Expr,
    actions: &BTreeSet<&str>,
    bound: &mut Bound,
) -> bool {
    let mut found = false;
    scoped::walk_expr(expression, bound, &mut action_read(actions, &mut found));
    found
}

pub(crate) fn expr_reads_after(expression: &Expr) -> bool {
    crate::stack::maybe_grow(|| expr_reads_after_inner(expression))
}

pub(super) fn expr_reads_after_inner(expression: &Expr) -> bool {
    let block = |block: &Block| block_reads_after(block);
    match &expression.kind {
        ExprKind::Prime(_) | ExprKind::After(_) => true,
        ExprKind::Unary(_, value)
        | ExprKind::Parenthesized(value)
        | ExprKind::Member(value, _)
        | ExprKind::Position(value, _) => expr_reads_after(value),
        ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
            expr_reads_after(left) || expr_reads_after(right)
        }
        ExprKind::Call(callee, arguments) => {
            expr_reads_after(callee) || arguments.iter().any(expr_reads_after)
        }
        ExprKind::Tuple(values) => values.iter().any(expr_reads_after),
        ExprKind::Record { copy, fields, .. } => {
            copy.as_deref().is_some_and(expr_reads_after)
                || fields.iter().any(|(_, value, _)| expr_reads_after(value))
        }
        ExprKind::Slice(value, start, stop) => {
            expr_reads_after(value)
                || start.as_deref().is_some_and(expr_reads_after)
                || stop.as_deref().is_some_and(expr_reads_after)
        }
        ExprKind::MapLiteral { spread, entries } => {
            spread.as_deref().is_some_and(expr_reads_after)
                || entries
                    .iter()
                    .any(|(key, value)| expr_reads_after(key) || expr_reads_after(value))
        }
        ExprKind::Map { binders, value } => {
            binders
                .iter()
                .any(|binder| expr_reads_after(&binder.domain))
                || block(value)
        }
        ExprKind::SetFilter { binders, predicate }
        | ExprKind::ListFilter { binders, predicate } => {
            binders
                .iter()
                .any(|binder| expr_reads_after(&binder.domain))
                || block(predicate)
        }
        ExprKind::SetMap {
            binders,
            value,
            predicate,
        }
        | ExprKind::ListMap {
            binders,
            value,
            predicate,
        } => {
            binders
                .iter()
                .any(|binder| expr_reads_after(&binder.domain))
                || expr_reads_after(value)
                || predicate.as_deref().is_some_and(block)
        }
        ExprKind::Quant { domain, value, .. } => expr_reads_after(domain) || block(value),
        ExprKind::Lambda(_, _, body) | ExprKind::Temporal(_, body) => block(body),
        ExprKind::Case(value, arms) => {
            expr_reads_after(value) || arms.iter().any(|(_, body)| block(body))
        }
        ExprKind::Int(_)
        | ExprKind::Bool(_)
        | ExprKind::String(_)
        | ExprKind::Unreachable(_)
        | ExprKind::Name(_) => false,
    }
}
