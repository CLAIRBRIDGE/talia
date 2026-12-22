use serde_json::Value;
use talia::tla_input::trace_map::{Ctor, Shape};

#[derive(Debug)]
pub(super) enum Gap {
    Unmapped(String),
    Form(String),
}

pub(super) fn text(value: &Value, shape: &Shape, depth: usize) -> Result<String, Gap> {
    let form = |what: &str| Gap::Form(format!("{what}: {value}"));
    let items = |tag: &str| value[tag].as_array().ok_or_else(|| form(tag));
    let all = |values: &[Value], shape: &Shape| -> Result<Vec<String>, Gap> {
        values
            .iter()
            .map(|value| text(value, shape, depth + 1))
            .collect()
    };
    Ok(match shape {
        Shape::Int => {
            if !value.is_i64() && !value.is_u64() {
                return Err(form("an integer"));
            }
            let digits = value.to_string();
            match digits.strip_prefix('-') {
                Some(magnitude) => format!("(0 - {magnitude})"),
                None => digits,
            }
        }
        Shape::Bool => match value.as_bool().ok_or_else(|| form("a Boolean"))? {
            true => "TRUE".into(),
            false => "FALSE".into(),
        },
        Shape::Str => string(value.as_str().ok_or_else(|| form("a string"))?),
        Shape::Enum(ctors) => {
            let name = value.as_str().ok_or_else(|| form("a model value"))?;
            let (_, member) = ctors
                .iter()
                .find(|(ctor, _)| ctor == name)
                .ok_or_else(|| form("a constructor of the enum"))?;
            member.clone()
        }
        Shape::Set(inner) => format!("{{{}}}", all(items("set")?, inner)?.join(", ")),
        Shape::Seq(inner) => {
            let values = items("list").or_else(|_| items("sequence"))?;
            format!("<<{}>>", all(values, inner)?.join(", "))
        }
        Shape::Tuple(shapes) => {
            let values = items("tuple")?;
            if values.len() != shapes.len() {
                return Err(form("a tuple of the type's length"));
            }
            let parts: Result<Vec<String>, Gap> = values
                .iter()
                .zip(shapes)
                .map(|(value, shape)| text(value, shape, depth + 1))
                .collect();
            format!("<<{}>>", parts?.join(", "))
        }
        Shape::Map(key_shape, value_shape) => {
            let entries = items("map")?;
            if entries.is_empty() {
                return Ok("<<>>".into());
            }
            let bound = format!("taliaTraceKey{depth}");
            let (mut keys, mut arms) = (Vec::new(), Vec::new());
            for entry in entries {
                let key = text(&entry["key"], key_shape, depth + 1)?;
                let value = text(&entry["value"], value_shape, depth + 1)?;
                arms.push(format!("{bound} = {key} -> {value}"));
                keys.push(key);
            }
            format!(
                "[{bound} \\in {{{}}} |-> CASE {}]",
                keys.join(", "),
                arms.join(" [] ")
            )
        }
        Shape::Record { fields, shaped } => {
            let given = value["fields"]
                .as_object()
                .ok_or_else(|| form("a record"))?;
            let present: Option<Vec<&str>> = if *shaped {
                let names = given
                    .get("record_shape")
                    .and_then(Value::as_str)
                    .ok_or_else(|| form("a record with record_shape"))?;
                Some(names.split(',').filter(|name| !name.is_empty()).collect())
            } else {
                None
            };
            let mut parts = Vec::new();
            for (talia, tla, shape) in fields {
                if present
                    .as_ref()
                    .is_some_and(|names| !names.contains(&tla.as_str()))
                {
                    continue;
                }
                let field = given.get(talia).ok_or_else(|| form("a record field"))?;
                parts.push(format!("{tla} |-> {}", text(field, shape, depth + 1)?));
            }
            if parts.is_empty() || present.is_some_and(|names| names.len() != parts.len()) {
                return Err(form("a record whose fields are those of its type"));
            }
            format!("[{}]", parts.join(", "))
        }
        Shape::Opt { none, payload } => match constructor(value) {
            Some(("Some", fields)) if fields.len() == 1 => {
                let inner = fields.values().next().expect("one field");
                text(inner, payload, depth)?
            }
            Some(("None", fields)) if fields.is_empty() => none.clone().ok_or_else(|| {
                Gap::Unmapped(
                    "an Option value None in a model without exactly one none constant".into(),
                )
            })?,
            _ => return Err(form("an Option value")),
        },
        Shape::Sum(ctors) => {
            let (name, given) = constructor(value).ok_or_else(|| form("a constructor"))?;
            let (_, ctor) = ctors
                .iter()
                .find(|(ctor, _)| ctor == name)
                .ok_or_else(|| form("a constructor of the sum"))?;
            match ctor {
                Ctor::Kind(shape) => {
                    let inner = given.get("value").ok_or_else(|| form("a payload"))?;
                    text(inner, shape, depth)?
                }
                Ctor::Atom(constant) if given.is_empty() => constant.clone(),
                Ctor::Atom(_) => return Err(form("a fieldless constructor")),
                Ctor::Fields { tag, fields } => {
                    let mut parts: Vec<String> = tag
                        .iter()
                        .map(|(field, tag)| format!("{field} |-> {}", string(tag)))
                        .collect();
                    for (talia, tla, shape) in fields {
                        let field = given.get(talia).ok_or_else(|| form("a field"))?;
                        parts.push(format!("{tla} |-> {}", text(field, shape, depth + 1)?));
                    }
                    if parts.is_empty() {
                        return Err(form("a constructor with no TLA+ field"));
                    }
                    format!("[{}]", parts.join(", "))
                }
            }
        }
        Shape::Unmapped(reason) => return Err(Gap::Unmapped(reason.clone())),
    })
}

fn constructor(value: &Value) -> Option<(&str, serde_json::Map<String, Value>)> {
    match value {
        Value::String(name) => Some((name, serde_json::Map::new())),
        Value::Object(object) => Some((
            object.get("record")?.as_str()?,
            object.get("fields")?.as_object()?.clone(),
        )),
        _ => None,
    }
}

pub(super) fn string(text: &str) -> String {
    let mut out = String::from("\"");
    for character in text.chars() {
        match character {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            other => out.push(other),
        }
    }
    out.push('"');
    out
}
