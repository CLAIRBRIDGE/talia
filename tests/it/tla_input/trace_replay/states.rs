use serde_json::{Value, json};
use std::collections::BTreeMap;

pub(super) type State = BTreeMap<String, Value>;

pub(super) fn states(trace: &Value) -> Result<Vec<State>, String> {
    let steps = trace["steps"].as_array().ok_or("a trace with no steps")?;
    let mut current = State::new();
    let mut states = Vec::new();
    for (index, step) in steps.iter().enumerate() {
        if (index == 0) != (step["initial"] == true) {
            return Err(format!("step {index} is initial: {}", step["initial"]));
        }
        let changes = step["changes"].as_array().ok_or("a step with no changes")?;
        for change in changes {
            let path = change["path"].as_str().ok_or("a change with no path")?;
            apply(&mut current, path, &change["before"], &change["after"])
                .map_err(|error| format!("step {index}, {path}: {error}"))?;
        }
        states.push(current.clone());
    }
    Ok(states)
}

fn apply(state: &mut State, path: &str, before: &Value, after: &Value) -> Result<(), String> {
    let (root, keys) = talia::trace::split_path(path).ok_or("the path does not split")?;
    let keys = keys
        .iter()
        .map(|key| talia::trace::parse_key(key).ok_or(format!("the key {key} does not parse")))
        .collect::<Result<Vec<_>, _>>()?;
    if keys.is_empty() {
        let old = state.insert(root.to_string(), after.clone());
        return match (old, before.is_null()) {
            (None, true) => Ok(()),
            (Some(old), false) if plain(&old) == plain(before) => Ok(()),
            (old, _) => Err(format!(
                "the change starts from {before}, the state was {old:?}"
            )),
        };
    }
    let value = state.get_mut(root).ok_or("no such state")?;
    set(value, &keys, before, after)
}

fn set(
    value: &mut Value,
    keys: &[talia::trace::Value],
    before: &Value,
    after: &Value,
) -> Result<(), String> {
    if !value["map"].is_array() {
        return Err(format!("a key of a value that is not a map: {value}"));
    }
    let entries = value["map"].as_array_mut().expect("a map");
    let key = serde_json::to_value(&keys[0]).map_err(|error| error.to_string())?;
    let at = entries
        .iter()
        .position(|entry| plain(&entry["key"]) == plain(&key));
    match (keys.len(), at) {
        (1, Some(at)) if plain(&entries[at]["value"]) == plain(before) => {
            entries[at]["value"] = after.clone();
            Ok(())
        }
        (1, Some(at)) => Err(format!(
            "the change starts from {before}, the map holds {}",
            entries[at]["value"]
        )),
        (1, None) if before.is_null() => {
            entries.push(json!({"key": key, "value": after}));
            Ok(())
        }
        (_, Some(at)) => set(&mut entries[at]["value"], &keys[1..], before, after),
        _ => Err(format!("the map has no key {key}")),
    }
}

pub(super) fn plain(value: &Value) -> Value {
    match value {
        Value::Object(object)
            if object
                .get("fields")
                .is_some_and(|fields| fields == &json!({})) =>
        {
            object.get("record").cloned().unwrap_or(Value::Null)
        }
        Value::Object(object) => Value::Object(
            object
                .iter()
                .map(|(name, inner)| (name.clone(), plain(inner)))
                .collect(),
        ),
        Value::Array(items) => Value::Array(items.iter().map(plain).collect()),
        other => other.clone(),
    }
}
