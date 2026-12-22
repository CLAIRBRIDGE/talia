use super::*;

pub(super) fn model_index(body: &str) -> Option<Value> {
    let document: Value = serde_json::from_str(body).ok()?;
    if document["diagnostics"]
        .as_array()
        .is_none_or(|diagnostics| !diagnostics.is_empty())
    {
        return None;
    }
    let model = &document["model"];
    let named = |items: &Value, entry: &dyn Fn(&Value) -> Value| -> Value {
        items.as_array().into_iter().flatten().map(entry).collect()
    };
    Some(json!({
        "files": document["sources"],
        "scenarios": document["scenarios"],
        "state": named(&model["state"], &|state| json!({
            "name": state["name"],
            "type": state["type"],
            "at": at(&state["source"]),
        })),
        "actions": named(&model["actions"], &|action| json!({
            "name": action["name"],
            "at": at(&action["source"]),
        })),
        "checks": named(&model["properties"], &|property| json!({
            "name": property["name"],
            "kind": property["kind"],
            "at": at(&property["source"]),
        })),
        "diagrams": named(&model["machines"], &|machine| json!({
            "state": machine["state"],
            "kind": machine["kind"],
            "note": (machine["kind"] != "enum")
                .then_some(crate::view::FALLBACK_NOTE),
            "states": machine["nodes"]
                .as_array()
                .into_iter()
                .flatten()
                .filter(|node| node["kind"] != "any")
                .map(|node| node["name"].clone())
                .collect::<Vec<_>>(),
        })),
    }))
}

fn at(source: &Value) -> Value {
    match (source["file"].as_str(), source["line"].as_u64()) {
        (Some(file), Some(line)) => Value::String(format!("{file}:{line}")),
        _ => Value::Null,
    }
}
