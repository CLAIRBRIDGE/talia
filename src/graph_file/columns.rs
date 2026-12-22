use super::{Cells, Column};
use crate::budget::{Graph, Path, Step};
use crate::trace::Value;
use std::collections::{HashMap, HashSet};

pub fn columns(graph: &Graph) -> Result<Vec<Column>, String> {
    let names = column_names(graph);
    let mut columns = Vec::with_capacity(names.len());
    for (path, name) in names.into_iter().enumerate() {
        let values = graph.values.get(path).map_or(&[][..], Vec::as_slice);
        columns.push(Column {
            name,
            cells: cells(values)?,
        });
    }
    Ok(columns)
}

pub fn column_names(graph: &Graph) -> Vec<String> {
    let short: Vec<String> = graph
        .paths
        .iter()
        .map(|path| name_of(&graph.variables, path, false))
        .collect();
    let mut count: HashMap<&str, usize> = HashMap::new();
    for name in &short {
        *count.entry(name).or_default() += 1;
    }
    let names = graph
        .paths
        .iter()
        .zip(&short)
        .map(|(path, name)| match count[name.as_str()] {
            1 => name.clone(),
            _ => name_of(&graph.variables, path, true),
        })
        .collect();
    unique(names)
}

pub fn path_name(variables: &[String], path: &Path) -> String {
    name_of(variables, path, false)
}

fn name_of(variables: &[String], path: &Path, kinds: bool) -> String {
    let mut name = variables
        .get(path.variable)
        .map_or("undefined", String::as_str)
        .to_owned();
    for step in &path.steps {
        match step {
            Step::Key { key } => {
                name.push('[');
                name.push_str(&page_text(key));
                name.push(']');
            }
            Step::Field { record, field } => {
                if kinds {
                    name.push('.');
                    name.push_str(record);
                }
                name.push('.');
                name.push_str(field);
            }
        }
    }
    name
}

pub(super) fn unique(names: Vec<String>) -> Vec<String> {
    let mut taken: HashSet<String> = HashSet::with_capacity(names.len());
    let mut next: HashMap<String, usize> = HashMap::new();
    let mut out = Vec::with_capacity(names.len());
    for name in names {
        if taken.insert(name.clone()) {
            out.push(name);
            continue;
        }
        let count = next.entry(name.clone()).or_insert(2);
        loop {
            let candidate = format!("{name}#{count}");
            *count += 1;
            if taken.insert(candidate.clone()) {
                out.push(candidate);
                break;
            }
        }
    }
    out
}

fn cells(values: &[Value]) -> Result<Cells, String> {
    let ints: Option<Vec<i64>> = values
        .iter()
        .map(|value| match value {
            Value::Int(text) => text
                .parse()
                .ok()
                .filter(|int: &i64| int.to_string() == *text),
            _ => None,
        })
        .collect();
    if let Some(ints) = ints {
        return Ok(Cells::Int(ints));
    }
    let texts: Vec<String> = values.iter().map(Value::human).collect();
    let mut seen = HashSet::with_capacity(texts.len());
    if texts.iter().all(|text| seen.insert(text.as_str())) {
        return Ok(Cells::Text(texts));
    }
    values
        .iter()
        .map(|value| serde_json::to_string(value).map_err(|error| error.to_string()))
        .collect::<Result<_, _>>()
        .map(Cells::Json)
}

fn page_text(value: &Value) -> String {
    let all = |values: &[Value], open: &str, close: &str| {
        let items: Vec<String> = values.iter().map(page_text).collect();
        format!("{open}{}{close}", items.join(", "))
    };
    match value {
        Value::Bool(value) => value.to_string(),
        Value::Int(text) => number_text(text),
        Value::String(text) | Value::Atom(text) => text.clone(),
        Value::Map(entries) => {
            let entries: Vec<String> = entries
                .iter()
                .map(|(key, value)| format!("{}: {}", page_text(key), page_text(value)))
                .collect();
            format!("{{{}}}", entries.join(", "))
        }
        Value::Record(name, fields) if fields.is_empty() => name.clone(),
        Value::Record(name, fields) => {
            let fields: Vec<String> = fields
                .iter()
                .map(|(field, value)| format!("{field}: {}", page_text(value)))
                .collect();
            format!("{name}({})", fields.join(", "))
        }
        Value::Set(values) => all(values, "{", "}"),
        Value::Tuple(values) => all(values, "(", ")"),
        Value::List(values) | Value::Sequence(values) => all(values, "[", "]"),
    }
}

fn number_text(text: &str) -> String {
    let number: f64 = text.parse().unwrap_or(f64::NAN);
    if number == 0.0 {
        return "0".to_owned();
    }
    if number.abs() < 1e21 {
        return number.to_string();
    }
    format!("{number:e}").replacen('e', "e+", 1)
}
