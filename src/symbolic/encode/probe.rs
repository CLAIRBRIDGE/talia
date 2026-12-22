use super::*;

pub(crate) fn evaluate_constant(
    model: &core::Model,
    checked: &Checked,
    scenario: &str,
    name: &str,
) -> Result<trace::Value, String> {
    let model = &specialize::generics(model);
    let bounds = crate::backend::list_bounds::analyze(model, None)
        .map_err(|error| {
            format!(
                "not supported on the symbolic engine (Z3) yet: cannot compute the longest length of {}: {}",
                error.name, error.reason
            )
        })?;
    let encoder = Encoder::new(model, checked, scenario, &bounds)?;
    let symbol = model
        .symbols
        .iter()
        .position(|symbol| symbol.source_name == name)
        .map(SymbolId)
        .ok_or_else(|| format!("no constant {name}"))?;
    let Some(DefinitionKind::Value(expression)) = encoder.definitions[symbol.0] else {
        return Err(format!("{name} is not a constant"));
    };
    let value = encoder.constant(*expression, &mut HashMap::new())?;
    let value = match model.symbol(symbol).ty.as_ref() {
        Some(ty) => constant_with_type(value, ty),
        None => value,
    };
    Ok(trace_value(&value))
}

fn trace_value(value: &Constant) -> trace::Value {
    let all = |values: &[Constant]| values.iter().map(trace_value).collect();
    match value {
        Constant::Int(value) => trace::Value::Int(value.clone()),
        Constant::Bool(value) => trace::Value::Bool(*value),
        Constant::Enum(_, variant) => trace::Value::Atom(variant.clone()),
        Constant::Record(_, constructor, fields) if fields.is_empty() => {
            trace::Value::Atom(constructor.clone())
        }
        Constant::Record(_, constructor, fields) => trace::Value::Record(
            constructor.clone(),
            fields
                .iter()
                .map(|(name, value)| (name.clone(), trace_value(value)))
                .collect(),
        ),
        Constant::Tuple(values) => trace::Value::Tuple(all(values)),
        Constant::Set(_, values) => trace::Value::Set(all(values)),
        Constant::List(_, values) => trace::Value::List(all(values)),
        Constant::Map(_, _, entries) => {
            let mut map: Vec<(&Constant, &Constant)> = Vec::new();
            for (key, value) in entries {
                match map.iter_mut().find(|(seen, _)| *seen == key) {
                    Some(entry) => entry.1 = value,
                    None => map.push((key, value)),
                }
            }
            trace::Value::Map(
                map.into_iter()
                    .map(|(key, value)| (trace_value(key), trace_value(value)))
                    .collect(),
            )
        }
    }
}
