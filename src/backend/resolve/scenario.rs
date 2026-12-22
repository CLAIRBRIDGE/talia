use super::*;

pub(super) fn scenario_list_length(value: &ast::Expr) -> Option<usize> {
    match &value.kind {
        ast::ExprKind::Call(callee, values) => match crate::check::call_name(callee).as_deref() {
            Some("list.of") => Some(values.len()),
            Some("list.empty") if values.is_empty() => Some(0),
            Some("list.append") if values.len() == 2 => {
                scenario_list_length(&values[0])?.checked_add(1)
            }
            Some("list.concat") if values.len() == 2 => {
                scenario_list_length(&values[0])?.checked_add(scenario_list_length(&values[1])?)
            }
            Some("list.rest") if values.len() == 1 => {
                Some(scenario_list_length(&values[0])?.saturating_sub(1))
            }
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn scenario_set_size(value: &ast::Expr) -> Option<usize> {
    let ast::ExprKind::Call(callee, values) = &value.kind else {
        return None;
    };
    match crate::check::call_name(callee).as_deref() {
        Some("set.of") => Some(values.len()),
        Some("set.empty") if values.is_empty() => Some(0),
        Some("set.insert") if values.len() == 2 => scenario_set_size(&values[0])?.checked_add(1),
        Some("set.union") if values.len() == 2 => {
            scenario_set_size(&values[0])?.checked_add(scenario_set_size(&values[1])?)
        }
        Some("set.intersect" | "set.difference" | "set.remove") if values.len() == 2 => {
            scenario_set_size(&values[0])
        }
        _ => None,
    }
}

pub(super) fn scenario_nested_list_capacity(value: &ast::Expr) -> usize {
    let own = scenario_list_length(value).unwrap_or(0);
    let nested = match &value.kind {
        ast::ExprKind::Parenthesized(value)
        | ast::ExprKind::After(value)
        | ast::ExprKind::Unary(_, value)
        | ast::ExprKind::Member(value, _)
        | ast::ExprKind::Position(value, _) => scenario_nested_list_capacity(value),
        ast::ExprKind::Binary(_, left, right) | ast::ExprKind::Index(left, right) => {
            scenario_nested_list_capacity(left).max(scenario_nested_list_capacity(right))
        }
        ast::ExprKind::Call(callee, values) => values
            .iter()
            .fold(scenario_nested_list_capacity(callee), |bound, value| {
                bound.max(scenario_nested_list_capacity(value))
            }),
        ast::ExprKind::Tuple(values) => values
            .iter()
            .map(scenario_nested_list_capacity)
            .max()
            .unwrap_or(0),
        ast::ExprKind::Record { copy, fields, .. } => copy
            .iter()
            .map(|value| scenario_nested_list_capacity(value))
            .chain(
                fields
                    .iter()
                    .map(|(_, value, _)| scenario_nested_list_capacity(value)),
            )
            .max()
            .unwrap_or(0),
        ast::ExprKind::MapLiteral { spread, entries } => spread
            .iter()
            .map(|value| scenario_nested_list_capacity(value))
            .chain(entries.iter().flat_map(|(key, value)| {
                [
                    scenario_nested_list_capacity(key),
                    scenario_nested_list_capacity(value),
                ]
            }))
            .max()
            .unwrap_or(0),
        _ => 0,
    };
    own.max(nested)
}

pub(super) fn scenario_strings(value: &ast::Expr, strings: &mut BTreeSet<String>) {
    use ast::ExprKind as K;
    fn push_block<'a>(block: &'a ast::Block, pending: &mut Vec<&'a ast::Expr>) {
        pending.extend(block.bindings.iter().map(|(_, value)| value));
        pending.push(&block.value);
    }
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        match &value.kind {
            K::String(text) => {
                strings.insert(text.clone());
            }
            K::Int(_) | K::Bool(_) | K::Name(_) | K::Prime(_) | K::Unreachable(_) => {}
            K::Parenthesized(inner)
            | K::After(inner)
            | K::Unary(_, inner)
            | K::Member(inner, _)
            | K::Position(inner, _) => pending.push(inner),
            K::Binary(_, left, right) | K::Index(left, right) => {
                pending.push(left);
                pending.push(right);
            }
            K::Call(callee, arguments) => {
                pending.push(callee);
                pending.extend(arguments);
            }
            K::Tuple(values) => pending.extend(values),
            K::Record { copy, fields, .. } => {
                pending.extend(copy.as_deref());
                pending.extend(fields.iter().map(|(_, value, _)| value));
            }
            K::Slice(inner, start, stop) => {
                pending.push(inner);
                pending.extend(start.as_deref());
                pending.extend(stop.as_deref());
            }
            K::MapLiteral { spread, entries } => {
                pending.extend(spread.as_deref());
                for (key, value) in entries {
                    pending.push(key);
                    pending.push(value);
                }
            }
            K::Map { binders, value }
            | K::SetFilter {
                binders,
                predicate: value,
            }
            | K::ListFilter {
                binders,
                predicate: value,
            } => {
                pending.extend(binders.iter().map(|binder| &binder.domain));
                push_block(value, &mut pending);
            }
            K::SetMap {
                binders,
                value,
                predicate,
            }
            | K::ListMap {
                binders,
                value,
                predicate,
            } => {
                pending.extend(binders.iter().map(|binder| &binder.domain));
                pending.push(value);
                if let Some(predicate) = predicate {
                    push_block(predicate, &mut pending);
                }
            }
            K::Quant { domain, value, .. } => {
                pending.push(domain);
                push_block(value, &mut pending);
            }
            K::Lambda(_, _, body) | K::Temporal(_, body) => push_block(body, &mut pending),
            K::Case(value, arms) => {
                pending.push(value);
                for (_, block) in arms {
                    push_block(block, &mut pending);
                }
            }
        }
    }
}
