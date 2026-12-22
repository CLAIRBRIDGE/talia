use super::*;

pub(super) fn collect_generic_actuals(
    annotation: &TypeSyntax,
    actual: Ty,
    types: &Types,
    output: &mut Vec<(String, Ty)>,
) {
    if is_type_variable(&annotation.name) && annotation.args.is_empty() {
        output.push((annotation.name.clone(), actual));
        return;
    }
    match (
        annotation.name.as_str(),
        annotation.args.as_slice(),
        types.get(actual),
    ) {
        ("Set", [value], Type::Set(actual)) | ("List", [value], Type::List(actual)) => {
            collect_generic_actuals(value, *actual, types, output);
        }
        ("Map", [key, value], Type::Map(actual_key, actual_value)) => {
            collect_generic_actuals(key, *actual_key, types, output);
            collect_generic_actuals(value, *actual_value, types, output);
        }
        ("$Tuple", values, Type::Tuple(actuals)) if values.len() == actuals.len() => {
            for (value, actual) in values.iter().zip(actuals) {
                collect_generic_actuals(value, *actual, types, output);
            }
        }
        (name, values, Type::Parameterized(actual_name, actuals))
            if name == actual_name && values.len() == actuals.len() =>
        {
            for (value, actual) in values.iter().zip(actuals) {
                collect_generic_actuals(value, *actual, types, output);
            }
        }
        _ => {}
    }
}

pub(super) fn type_syntax_key(annotation: Option<&TypeSyntax>) -> String {
    let Some(annotation) = annotation else {
        return "_".into();
    };
    let arguments = annotation
        .args
        .iter()
        .map(|argument| type_syntax_key(Some(argument)))
        .collect::<Vec<_>>()
        .join(",");
    let range = annotation
        .range
        .as_ref()
        .map_or_else(String::new, |bounds| {
            format!(
                "[{}..{}]",
                expression_key(&bounds.0),
                expression_key(&bounds.1)
            )
        });
    format!("{}({arguments}){range}", annotation.name)
}

pub(super) fn recursive_calls<'a>(name: &str, body: &'a Block) -> Vec<&'a Expr> {
    fn block<'a>(name: &str, block: &'a Block, calls: &mut Vec<&'a Expr>) {
        for (_, value) in &block.bindings {
            expression(name, value, calls);
        }
        expression(name, &block.value, calls);
    }
    fn expression<'a>(name: &str, value: &'a Expr, calls: &mut Vec<&'a Expr>) {
        match &value.kind {
            ExprKind::Unary(_, inner)
            | ExprKind::Parenthesized(inner)
            | ExprKind::After(inner)
            | ExprKind::Member(inner, _)
            | ExprKind::Position(inner, _) => expression(name, inner, calls),
            ExprKind::Binary(_, left, right) | ExprKind::Index(left, right) => {
                expression(name, left, calls);
                expression(name, right, calls);
            }
            ExprKind::Call(callee, arguments) => {
                if call_name(callee).as_deref() == Some(name) {
                    calls.push(value);
                }
                expression(name, callee, calls);
                for argument in arguments {
                    expression(name, argument, calls);
                }
            }
            ExprKind::Tuple(values) => {
                for value in values {
                    expression(name, value, calls);
                }
            }
            ExprKind::Record { copy, fields, .. } => {
                if let Some(copy) = copy {
                    expression(name, copy, calls);
                }
                for (_, value, _) in fields {
                    expression(name, value, calls);
                }
            }
            ExprKind::Slice(source, start, stop) => {
                expression(name, source, calls);
                for bound in [start.as_deref(), stop.as_deref()].into_iter().flatten() {
                    expression(name, bound, calls);
                }
            }
            ExprKind::MapLiteral { spread, entries } => {
                if let Some(spread) = spread {
                    expression(name, spread, calls);
                }
                for (key, value) in entries {
                    expression(name, key, calls);
                    expression(name, value, calls);
                }
            }
            ExprKind::Map { binders, value }
            | ExprKind::SetFilter {
                binders,
                predicate: value,
            }
            | ExprKind::ListFilter {
                binders,
                predicate: value,
            } => {
                for binder in binders {
                    expression(name, &binder.domain, calls);
                }
                block(name, value, calls);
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
                for binder in binders {
                    expression(name, &binder.domain, calls);
                }
                if let Some(predicate) = predicate {
                    block(name, predicate, calls);
                }
                expression(name, value, calls);
            }
            ExprKind::Quant { domain, value, .. } => {
                expression(name, domain, calls);
                block(name, value, calls);
            }
            ExprKind::Lambda(_, _, body) | ExprKind::Temporal(_, body) => block(name, body, calls),
            ExprKind::Case(input, arms) => {
                expression(name, input, calls);
                for (_, arm) in arms {
                    block(name, arm, calls);
                }
            }
            ExprKind::Int(_)
            | ExprKind::Bool(_)
            | ExprKind::String(_)
            | ExprKind::Unreachable(_)
            | ExprKind::Name(_)
            | ExprKind::Prime(_) => {}
        }
    }

    let mut calls = Vec::new();
    block(name, body, &mut calls);
    calls
}
