use super::*;

pub(super) fn binary_value(
    operator: &str,
    left: ConstantValue,
    right: ConstantValue,
) -> std::result::Result<ConstantValue, ConstantError> {
    use ConstantValue as V;
    let value = match (operator, left, right) {
        ("+", V::Int(left), V::Int(right)) => {
            V::Int(left.checked_add(right).ok_or(ConstantError::Unknown)?)
        }
        ("-", V::Int(left), V::Int(right)) => {
            V::Int(left.checked_sub(right).ok_or(ConstantError::Unknown)?)
        }
        ("*", V::Int(left), V::Int(right)) => {
            V::Int(left.checked_mul(right).ok_or(ConstantError::Unknown)?)
        }
        ("%", V::Int(left), V::Int(right)) => V::Int(modulo(left, right)?),
        (operator @ ("union" | "intersect" | "-"), left, right) => {
            let left = constant_set(left)?;
            let right = constant_set(right)?;
            V::Set(match operator {
                "union" => left.union(&right).cloned().collect(),
                "intersect" => left.intersection(&right).cloned().collect(),
                _ => left.difference(&right).cloned().collect(),
            })
        }
        ("..", V::Int(left), V::Int(right)) => range(left, right),
        ("<", V::Int(left), V::Int(right)) => V::Bool(left < right),
        (">", V::Int(left), V::Int(right)) => V::Bool(left > right),
        ("<=", V::Int(left), V::Int(right)) => V::Bool(left <= right),
        (">=", V::Int(left), V::Int(right)) => V::Bool(left >= right),
        ("==", left, right) => V::Bool(left == right),
        ("!=", left, right) => V::Bool(left != right),
        ("&&", V::Bool(left), V::Bool(right)) => V::Bool(left && right),
        ("||", V::Bool(left), V::Bool(right)) => V::Bool(left || right),
        ("=>", V::Bool(left), V::Bool(right)) => V::Bool(!left || right),
        ("<=>", V::Bool(left), V::Bool(right)) => V::Bool(left == right),
        _ => return Err(ConstantError::Unknown),
    };
    Ok(value)
}

pub(super) fn builtin_value(
    name: &str,
    arguments: &[Expr],
    evaluator: &ConstantEvaluator<'_>,
    environment: &ConstantEnv,
    active: &mut BTreeSet<String>,
) -> std::result::Result<Option<ConstantValue>, ConstantError> {
    use ConstantValue as V;
    let mut values = || {
        arguments
            .iter()
            .map(|argument| constant_value(argument, evaluator, environment, active))
            .collect::<std::result::Result<Vec<_>, _>>()
    };
    let value = match name {
        "set.empty" => V::Set(BTreeSet::new()),
        "set.of" => V::Set(values()?.into_iter().collect()),
        "set.range" => {
            let values = values()?;
            let [V::Int(low), V::Int(high)] = values.as_slice() else {
                return Err(ConstantError::Unknown);
            };
            range(*low, *high)
        }
        "set.insert" => {
            let mut values = values()?;
            let inserted = values.pop().ok_or(ConstantError::Unknown)?;
            let original = values.pop().ok_or(ConstantError::Unknown)?;
            let mut set = constant_set(original)?;
            set.insert(inserted);
            V::Set(set)
        }
        "set.union" | "set.intersect" | "set.difference" => {
            let values = values()?;
            let [left, right] = values.as_slice() else {
                return Err(ConstantError::Unknown);
            };
            let left = constant_set(left.clone())?;
            let right = constant_set(right.clone())?;
            let set = match name {
                "set.union" => left.union(&right).cloned().collect(),
                "set.intersect" => left.intersection(&right).cloned().collect(),
                _ => left.difference(&right).cloned().collect(),
            };
            V::Set(set)
        }
        "set.remove" => {
            let mut values = values()?;
            let removed = values.pop().ok_or(ConstantError::Unknown)?;
            let original = values.pop().ok_or(ConstantError::Unknown)?;
            let mut set = constant_set(original)?;
            set.remove(&removed);
            V::Set(set)
        }
        "list.empty" => V::List(Vec::new()),
        "list.of" => V::List(values()?),
        "list.append" => {
            let mut values = values()?;
            let appended = values.pop().ok_or(ConstantError::Unknown)?;
            let Some(V::List(mut list)) = values.pop() else {
                return Err(ConstantError::Unknown);
            };
            list.push(appended);
            V::List(list)
        }
        "min" | "max" => {
            let values = values()?;
            let [V::Int(left), V::Int(right)] = values.as_slice() else {
                return Err(ConstantError::Unknown);
            };
            V::Int(if name == "min" {
                (*left).min(*right)
            } else {
                (*left).max(*right)
            })
        }
        "int.mod" => {
            let values = values()?;
            let [V::Int(left), V::Int(right)] = values.as_slice() else {
                return Err(ConstantError::Unknown);
            };
            V::Int(modulo(*left, *right)?)
        }
        _ => return Ok(None),
    };
    Ok(Some(value))
}

fn modulo(left: i64, right: i64) -> std::result::Result<i64, ConstantError> {
    if right <= 0 {
        return Err(ConstantError::Unknown);
    }
    Ok(left.rem_euclid(right))
}

fn range(low: i64, high: i64) -> ConstantValue {
    constant_set(ConstantValue::Range(low, high))
        .map_or(ConstantValue::Range(low, high), ConstantValue::Set)
}

pub(in crate::check) fn constant_set(
    value: ConstantValue,
) -> std::result::Result<BTreeSet<ConstantValue>, ConstantError> {
    match value {
        ConstantValue::Set(values) => Ok(values),
        ConstantValue::Range(low, high) if low > high => Ok(BTreeSet::new()),
        ConstantValue::Range(low, high) if high.saturating_sub(low) <= 100_000 => {
            Ok((low..=high).map(ConstantValue::Int).collect())
        }
        _ => Err(ConstantError::Unknown),
    }
}

pub(super) fn display_expression(expression: &Expr) -> String {
    match &expression.unparenthesized().kind {
        ExprKind::Int(value) | ExprKind::Name(value) => value.clone(),
        ExprKind::Bool(true) => "True".into(),
        ExprKind::Bool(false) => "False".into(),
        ExprKind::String(value) => format!("\"{value}\""),
        ExprKind::Unary(operator, value) => {
            format!("{operator}{}", display_expression(value))
        }
        ExprKind::Binary(operator, left, right) if operator == ".." => format!(
            "{}..{}",
            display_expression(left),
            display_expression(right)
        ),
        ExprKind::Binary(operator, left, right) => format!(
            "{} {operator} {}",
            display_expression(left),
            display_expression(right)
        ),
        ExprKind::Call(callee, arguments) => format!(
            "{}({})",
            display_expression(callee),
            arguments
                .iter()
                .map(display_expression)
                .collect::<Vec<_>>()
                .join(", ")
        ),
        ExprKind::Member(root, member) => format!("{}.{member}", display_expression(root)),
        _ => super::expression_key(expression),
    }
}
