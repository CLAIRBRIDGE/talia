use super::table::{self, Decode};
use super::{Encoding, GraphFile, META_FILE, SCHEMA, STATES_FILE, STEPS_FILE};
use serde::Deserialize;
use serde_json::value::RawValue;
use std::collections::HashMap;
use std::{fs, path::Path as FilePath};

#[derive(Deserialize)]
struct Schema {
    schema: String,
}

#[derive(Deserialize)]
struct Head {
    states: usize,
    steps: usize,
    values: Vec<Vec<Box<RawValue>>>,
    actions: Vec<ActionHead>,
    columns: Vec<ColumnHead>,
}

#[derive(Deserialize)]
struct ActionHead {
    action: String,
    line: u32,
}

#[derive(Deserialize)]
struct ColumnHead {
    name: String,
    encoding: Encoding,
    #[serde(default)]
    texts: Vec<String>,
}

pub fn read(dir: &FilePath) -> Result<GraphFile, String> {
    let file = dir.join(META_FILE);
    let meta = fs::read_to_string(&file)
        .map_err(|error| format!("cannot read {}: {error}", file.display()))?;
    let not_graph =
        |error: serde_json::Error| format!("{} is not a graph file: {error}", file.display());
    let schema: Schema = serde_json::from_str(&meta).map_err(not_graph)?;
    if schema.schema != SCHEMA {
        return Err(format!(
            "{} has schema {:?}; this Talia reads {SCHEMA:?}",
            file.display(),
            schema.schema
        ));
    }
    let head: Head = serde_json::from_str(&meta).map_err(not_graph)?;
    let states = read_states(dir, &head)?;
    let edges = read_steps(dir, &head)?;
    Ok(GraphFile {
        meta,
        states,
        edges,
    })
}

enum Lookup {
    Int(HashMap<i64, u32>),
    Text(HashMap<Vec<u8>, u32>),
}

fn read_states(dir: &FilePath, head: &Head) -> Result<Vec<Vec<Option<u32>>>, String> {
    let file = dir.join(META_FILE);
    if head.columns.len() != head.values.len() {
        let (columns, paths) = (head.columns.len(), head.values.len());
        let file = file.display();
        return Err(format!("{file} has {columns} columns for {paths} paths"));
    }
    let mut lookups = Vec::with_capacity(head.columns.len());
    for (column, values) in head.columns.iter().zip(&head.values) {
        let name = &column.name;
        let bad = |what: &str| format!("{}: column {name:?} {what}", file.display());
        let index = |at: usize| u32::try_from(at).map_err(|_| bad("has too many values"));
        let lookup = match column.encoding {
            Encoding::Int => {
                let mut map = HashMap::with_capacity(values.len());
                for (at, value) in values.iter().enumerate() {
                    let text = value.get();
                    let int = text
                        .parse::<i64>()
                        .map_err(|_| bad(&format!("is int, and its value {text} is not")))?;
                    map.insert(int, index(at)?);
                }
                Lookup::Int(map)
            }
            Encoding::Text | Encoding::Json => {
                let texts: Vec<&str> = match column.encoding {
                    Encoding::Text => column.texts.iter().map(String::as_str).collect(),
                    _ => values.iter().map(|value| value.get()).collect(),
                };
                if texts.len() != values.len() {
                    return Err(bad("does not have one text for each value"));
                }
                let mut map = HashMap::with_capacity(texts.len());
                for (at, text) in texts.into_iter().enumerate() {
                    map.insert(text.as_bytes().to_vec(), index(at)?);
                }
                Lookup::Text(map)
            }
        };
        lookups.push(lookup);
    }
    let decodes: Vec<(&str, Decode)> = head
        .columns
        .iter()
        .zip(&lookups)
        .map(|(column, lookup)| {
            let decode = match lookup {
                Lookup::Int(map) => Decode::Int(map),
                Lookup::Text(map) => Decode::Text(map),
            };
            (column.name.as_str(), decode)
        })
        .collect();
    let mut states = vec![Vec::with_capacity(decodes.len()); head.states];
    let file = dir.join(STATES_FILE);
    table::read(&file, &decodes, head.states, |_, row, cell| {
        states[row].push(cell);
        Ok(())
    })?;
    Ok(states)
}

fn read_steps(dir: &FilePath, head: &Head) -> Result<Vec<[u32; 3]>, String> {
    let mut names: HashMap<Vec<u8>, u32> = HashMap::new();
    let mut actions: HashMap<(u32, u32), u32> = HashMap::with_capacity(head.actions.len());
    for (index, action) in head.actions.iter().enumerate() {
        let next = names.len() as u32;
        let name = *names
            .entry(action.action.as_bytes().to_vec())
            .or_insert(next);
        actions.insert((name, action.line), index as u32);
    }
    let columns = [
        ("from", Decode::Number),
        ("to", Decode::Number),
        ("action", Decode::Text(&names)),
        ("line", Decode::Number),
    ];
    let file = dir.join(STEPS_FILE);
    let mut edges = vec![[0; 3]; head.steps];
    table::read(&file, &columns, head.steps, |column, row, cell| {
        let cell = cell.unwrap_or_default();
        if column < 3 {
            edges[row][column] = cell;
            return Ok(());
        }
        let action = actions.get(&(edges[row][2], cell)).ok_or_else(|| {
            let (file, fault) = (file.display(), table::NOT_A_VALUE);
            format!("cannot read {file}: the action and line of row {row} {fault}")
        })?;
        edges[row][2] = *action;
        Ok(())
    })?;
    Ok(edges)
}
