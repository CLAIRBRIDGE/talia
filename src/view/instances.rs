use super::*;

pub(super) fn scalar_display() -> InstanceDisplay {
    InstanceDisplay {
        keys: Vec::new(),
        total: 0,
        generic: false,
    }
}

pub(super) fn generic_display() -> InstanceDisplay {
    InstanceDisplay {
        keys: vec!["key".into()],
        total: 0,
        generic: true,
    }
}

pub(super) fn instance_display(
    declarations: &[Decl],
    state: &Decl,
    selected_scenario: Option<&str>,
) -> InstanceDisplay {
    let DeclKind::State {
        domain: Some(domain),
        ..
    } = &state.kind
    else {
        return scalar_display();
    };
    let bindings = selected_scenario
        .and_then(|selected| {
            declarations.iter().find(|declaration| {
                declaration.name == selected
                    && matches!(declaration.kind, DeclKind::Scenario { .. })
            })
        })
        .and_then(|scenario| match &scenario.kind {
            DeclKind::Scenario { values, .. } => Some(
                values
                    .iter()
                    .map(|(name, value)| (name.as_str(), value))
                    .collect::<BTreeMap<_, _>>(),
            ),
            _ => None,
        })
        .unwrap_or_default();
    let Some(value) = constant_value(domain, declarations, &bindings, &mut BTreeSet::new()) else {
        return generic_display();
    };
    let (keys, total) = match value {
        ConstantValue::Set(values) => {
            let total = values.len();
            let keys = values
                .iter()
                .take(INSTANCE_LIMIT)
                .map(show_constant)
                .collect();
            (keys, total)
        }
        ConstantValue::Range(start, end) => {
            let total = if start <= end {
                end.checked_sub(start)
                    .and_then(|width| width.checked_add(1))
                    .and_then(|count| usize::try_from(count).ok())
                    .unwrap_or(usize::MAX)
            } else {
                0
            };
            let keys = (0..total.min(INSTANCE_LIMIT))
                .map(|offset| start.saturating_add(offset as i64).to_string())
                .collect();
            (keys, total)
        }
        _ => return generic_display(),
    };
    InstanceDisplay {
        keys,
        total,
        generic: false,
    }
}

pub(super) fn constant_value<'a>(
    expression: &'a Expr,
    declarations: &'a [Decl],
    bindings: &BTreeMap<&str, &'a Expr>,
    active: &mut BTreeSet<String>,
) -> Option<ConstantValue> {
    match &expression.kind {
        ExprKind::Int(value) => value.parse().ok().map(ConstantValue::Int),
        ExprKind::Bool(value) => Some(ConstantValue::Bool(*value)),
        ExprKind::String(value) => Some(ConstantValue::String(value.clone())),
        ExprKind::Name(name) | ExprKind::Prime(name) => {
            if let Some(value) = bindings.get(name.as_str()) {
                return constant_value(value, declarations, bindings, active);
            }
            let declaration = declarations
                .iter()
                .find(|declaration| declaration.name == *name);
            match declaration.map(|declaration| &declaration.kind) {
                Some(DeclKind::Const(value, _)) if active.insert(name.clone()) => {
                    let result = constant_value(value, declarations, bindings, active);
                    active.remove(name);
                    result
                }
                Some(DeclKind::Param(_)) => None,
                Some(_) => None,
                None => Some(ConstantValue::Symbol(name.clone())),
            }
        }
        ExprKind::Unary(operator, value) if operator == "-" => {
            let ConstantValue::Int(value) = constant_value(value, declarations, bindings, active)?
            else {
                return None;
            };
            value.checked_neg().map(ConstantValue::Int)
        }
        ExprKind::Binary(operator, left, right) => {
            let left = constant_value(left, declarations, bindings, active)?;
            let right = constant_value(right, declarations, bindings, active)?;
            let (ConstantValue::Int(left), ConstantValue::Int(right)) = (left, right) else {
                return None;
            };
            match operator.as_str() {
                "+" => left.checked_add(right).map(ConstantValue::Int),
                "-" => left.checked_sub(right).map(ConstantValue::Int),
                "*" => left.checked_mul(right).map(ConstantValue::Int),
                "%" if right > 0 => Some(ConstantValue::Int(left.rem_euclid(right))),
                ".." => Some(ConstantValue::Range(left, right)),
                _ => None,
            }
        }
        ExprKind::Call(callee, arguments) => {
            let name = expression_name(callee)?;
            match name.as_str() {
                "set.empty" => Some(ConstantValue::Set(BTreeSet::new())),
                "set.of" => arguments
                    .iter()
                    .map(|argument| constant_value(argument, declarations, bindings, active))
                    .collect::<Option<BTreeSet<_>>>()
                    .map(ConstantValue::Set),
                "set.union" if arguments.len() == 2 => {
                    let mut left = constant_set(constant_value(
                        &arguments[0],
                        declarations,
                        bindings,
                        active,
                    )?)?;
                    left.extend(constant_set(constant_value(
                        &arguments[1],
                        declarations,
                        bindings,
                        active,
                    )?)?);
                    Some(ConstantValue::Set(left))
                }
                "set.insert" if arguments.len() == 2 => {
                    let mut values = constant_set(constant_value(
                        &arguments[0],
                        declarations,
                        bindings,
                        active,
                    )?)?;
                    values.insert(constant_value(
                        &arguments[1],
                        declarations,
                        bindings,
                        active,
                    )?);
                    Some(ConstantValue::Set(values))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn constant_set(value: ConstantValue) -> Option<BTreeSet<ConstantValue>> {
    match value {
        ConstantValue::Set(values) => Some(values),
        ConstantValue::Range(start, end) if start > end => Some(BTreeSet::new()),
        ConstantValue::Range(start, end) if end.saturating_sub(start) <= 10_000 => Some(
            (start..=end)
                .map(ConstantValue::Int)
                .collect::<BTreeSet<_>>(),
        ),
        _ => None,
    }
}

pub(super) fn expression_name(expression: &Expr) -> Option<String> {
    match &expression.kind {
        ExprKind::Name(name) => Some(name.clone()),
        ExprKind::Member(root, member) => Some(format!("{}.{}", expression_name(root)?, member)),
        _ => None,
    }
}

pub(super) fn show_constant(value: &ConstantValue) -> String {
    match value {
        ConstantValue::Int(value) => value.to_string(),
        ConstantValue::Bool(value) => {
            if *value {
                "True".into()
            } else {
                "False".into()
            }
        }
        ConstantValue::String(value) => format!("\"{value}\""),
        ConstantValue::Symbol(value) => value.clone(),
        ConstantValue::Set(_) | ConstantValue::Range(_, _) => "collection".into(),
    }
}
