use super::*;
use crate::trace::Value;

pub fn evaluate_constant(
    model: &Checked,
    scenario: Option<&str>,
    name: &str,
) -> std::result::Result<Value, String> {
    let evaluator = ConstantEvaluator::new(model);
    let mut environment = ConstantEnv::new();
    let inputs = model
        .declarations
        .iter()
        .find_map(|declaration| match &declaration.kind {
            DeclKind::Scenario { values, .. } if Some(declaration.name.as_str()) == scenario => {
                Some(values)
            }
            _ => None,
        });
    for (parameter, value) in inputs.into_iter().flatten() {
        let value = constant_value(value, &evaluator, &environment, &mut BTreeSet::new())
            .map_err(|error| format!("scenario value {parameter}: {error:?}"))?;
        environment.insert(parameter.clone(), Some(value));
    }
    let expression = Expr {
        kind: ExprKind::Name(name.into()),
        span: Span {
            file: "<probe>".into(),
            line: 1,
            column: 1,
            start: 0,
            end: 0,
            node: None,
        },
    };
    let value = constant_value(&expression, &evaluator, &environment, &mut BTreeSet::new())
        .map_err(|error| format!("{error:?}"))?;
    trace_value(value)
}

fn trace_value(value: ConstantValue) -> std::result::Result<Value, String> {
    let all = |values: Vec<ConstantValue>| {
        values
            .into_iter()
            .map(trace_value)
            .collect::<std::result::Result<Vec<_>, _>>()
    };
    Ok(match value {
        ConstantValue::Int(value) => Value::Int(value.to_string()),
        ConstantValue::Bool(value) => Value::Bool(value),
        ConstantValue::String(value) => Value::String(value),
        ConstantValue::Symbol(value) => Value::Atom(value),
        ConstantValue::Set(values) => Value::Set(all(values.into_iter().collect())?),
        ConstantValue::Range(..) => Value::Set(all(constant_set(value)
            .map_err(|_| "range too wide".to_string())?
            .into_iter()
            .collect())?),
        ConstantValue::List(values) => Value::List(all(values)?),
        ConstantValue::Tuple(values) => Value::Tuple(all(values)?),
        ConstantValue::Map(entries) => Value::Map(
            entries
                .into_iter()
                .map(|(key, value)| Ok((trace_value(key)?, trace_value(value)?)))
                .collect::<std::result::Result<_, String>>()?,
        ),
        ConstantValue::Record(constructor, fields) => Value::Record(
            constructor,
            fields
                .into_iter()
                .map(|(name, value)| Ok((name, trace_value(value)?)))
                .collect::<std::result::Result<_, String>>()?,
        ),
    })
}
