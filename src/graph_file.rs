use crate::budget::{Action, Graph, Path};
use crate::source_record::SourceFile;
use parquet::data_type::ByteArray;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
#[cfg(test)]
use std::fs;
use std::{fs::File, path::Path as FilePath};
use table::{Field, Kind};

mod columns;
mod folder;
mod read;
mod table;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod tests_format;

pub use columns::{column_names, columns, path_name};
pub use folder::run_id;
pub use read::read;

pub const SCHEMA: &str = "talia-graph-v1";
pub const STATES_FILE: &str = "states.parquet";
pub const STEPS_FILE: &str = "steps.parquet";
pub const META_FILE: &str = "meta.json";
const ROW_GROUP: usize = 1_000_000;

pub struct Column {
    pub name: String,
    pub cells: Cells,
}

pub enum Cells {
    Int(Vec<i64>),
    Text(Vec<String>),
    Json(Vec<String>),
}

#[derive(Serialize)]
struct Members<'a> {
    variables: &'a [String],
    paths: &'a [Path],
    values: &'a [Vec<crate::trace::Value>],
    initial: &'a [usize],
    sources: &'a [SourceFile],
    run: &'a str,
}

#[derive(Serialize)]
struct Meta<'a, M> {
    schema: &'static str,
    states: usize,
    steps: usize,
    #[serde(flatten)]
    members: &'a M,
    actions: &'a [Action],
    columns: Vec<ColumnMeta<'a>>,
}

#[derive(Serialize)]
struct ColumnMeta<'a> {
    name: &'a str,
    encoding: Encoding,
    #[serde(skip_serializing_if = "Option::is_none")]
    texts: Option<&'a [String]>,
}

#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
enum Encoding {
    Int,
    Text,
    Json,
}

pub const STOPPED: &str = "the run stopped while the folder was written";

pub struct GraphFile {
    pub meta: String,
    pub states: Vec<Vec<Option<u32>>>,
    pub edges: Vec<[u32; 3]>,
}

pub fn write(
    dir: &FilePath,
    graph: &Graph,
    sources: &[SourceFile],
    run: &str,
) -> Result<(), String> {
    let members = Members {
        variables: &graph.variables,
        paths: &graph.paths,
        values: &graph.values,
        initial: &graph.initial,
        sources,
        run,
    };
    let stages = Stages::new();
    let columns = columns(graph)?;
    stages.at("columns");
    let written = write_parts(
        dir,
        &columns,
        &graph.states,
        &graph.edges,
        &graph.actions,
        &members,
    );
    stages.at("written");
    written
}

struct Stages(crate::clock::Instant);

impl Stages {
    fn new() -> Self {
        let stages = Self(crate::clock::Instant::now());
        stages.at("start");
        stages
    }

    fn at(&self, name: &'static str) {
        crate::observe::engine_event("graph_stage", || {
            serde_json::json!({
                "phase": "write",
                "stage": name,
                "resident": crate::memory::read_resident_bytes().unwrap_or(0),
                "ms": crate::observe::ms(self.0.elapsed()),
            })
        });
    }
}

pub fn write_parts(
    dir: &FilePath,
    columns: &[Column],
    states: &[Vec<Option<u32>>],
    edges: &[[usize; 3]],
    actions: &[Action],
    members: &impl Serialize,
) -> Result<(), String> {
    if u32::try_from(states.len()).is_err() {
        return Err("a graph file holds fewer than 2^32 states".into());
    }
    let names = columns::unique(columns.iter().map(|column| column.name.clone()).collect());
    for (column, name) in columns.iter().zip(&names) {
        if !distinct(&column.cells) {
            return Err(format!("two values of column {name:?} have the same cell"));
        }
    }
    let stages = Stages::new();
    folder::replace(dir, |dir| {
        write_steps(dir, edges, actions)?;
        stages.at("steps");
        write_states(dir, columns, &names, states)?;
        stages.at("states");
        write_meta(
            dir,
            columns,
            &names,
            states.len(),
            edges.len(),
            actions,
            members,
        )
    })
}

fn write_meta(
    dir: &FilePath,
    columns: &[Column],
    names: &[String],
    states: usize,
    steps: usize,
    actions: &[Action],
    members: &impl Serialize,
) -> Result<(), String> {
    let meta = Meta {
        schema: SCHEMA,
        states,
        steps,
        members,
        actions,
        columns: columns
            .iter()
            .zip(names)
            .map(|(column, name)| ColumnMeta {
                name,
                encoding: column.cells.encoding(),
                texts: match &column.cells {
                    Cells::Text(texts) => Some(texts.as_slice()),
                    _ => None,
                },
            })
            .collect(),
    };
    let file = dir.join(META_FILE);
    let cannot =
        |error: &dyn std::fmt::Display| format!("cannot write {}: {error}", file.display());
    let out = File::create(&file).map_err(|error| cannot(&error))?;
    let mut out = std::io::BufWriter::new(out);
    serde_json::to_writer(&mut out, &meta).map_err(|error| cannot(&error))?;
    std::io::Write::flush(&mut out).map_err(|error| cannot(&error))
}

impl Cells {
    fn encoding(&self) -> Encoding {
        match self {
            Self::Int(_) => Encoding::Int,
            Self::Text(_) => Encoding::Text,
            Self::Json(_) => Encoding::Json,
        }
    }
}

fn distinct(cells: &Cells) -> bool {
    match cells {
        Cells::Int(ints) => {
            let mut seen = HashSet::with_capacity(ints.len());
            ints.iter().all(|int| seen.insert(*int))
        }
        Cells::Text(texts) | Cells::Json(texts) => {
            let mut seen = HashSet::with_capacity(texts.len());
            texts.iter().all(|text| seen.insert(text.as_str()))
        }
    }
}

fn write_states(
    dir: &FilePath,
    columns: &[Column],
    names: &[String],
    states: &[Vec<Option<u32>>],
) -> Result<(), String> {
    let fields: Vec<Field> = columns
        .iter()
        .zip(names)
        .map(|(column, name)| Field {
            name,
            kind: match column.cells {
                Cells::Int(_) => Kind::Int64,
                Cells::Text(_) | Cells::Json(_) => Kind::Text,
            },
            optional: true,
            dictionary: true,
        })
        .collect();
    let bytes: Vec<Vec<ByteArray>> = columns
        .iter()
        .map(|column| match &column.cells {
            Cells::Int(_) => Vec::new(),
            Cells::Text(texts) | Cells::Json(texts) => texts
                .iter()
                .map(|text| ByteArray::from(text.as_str()))
                .collect(),
        })
        .collect();
    let file = dir.join(STATES_FILE);
    table::write(&file, &fields, states.len(), |column, rows, batch| {
        if crate::trace::interrupted() {
            return Err(STOPPED.into());
        }
        let first = rows.start;
        for (at, row) in states[rows].iter().enumerate() {
            let Some(value) = row.get(column).copied().flatten() else {
                batch.levels.push(0);
                continue;
            };
            let index = value as usize;
            let present = match &columns[column].cells {
                Cells::Int(ints) => ints.get(index).map(|int| batch.int64.push(*int)),
                _ => bytes[column]
                    .get(index)
                    .map(|cell| batch.text.push(cell.clone())),
            };
            if present.is_none() {
                let (state, name) = (first + at, &names[column]);
                return Err(format!(
                    "state {state} has value {index} at {name:?}, which has fewer values"
                ));
            }
            batch.levels.push(1);
        }
        Ok(())
    })
}

fn write_steps(dir: &FilePath, edges: &[[usize; 3]], actions: &[Action]) -> Result<(), String> {
    let mut seen = HashSet::with_capacity(actions.len());
    let mut lines = Vec::with_capacity(actions.len());
    for action in actions {
        let (name, line) = (&action.action, action.line);
        if !seen.insert((name.as_str(), line)) {
            return Err(format!(
                "the action {name:?} at line {line} is listed twice"
            ));
        }
        let line =
            i32::try_from(line).map_err(|_| format!("the line of action {name:?} is too large"))?;
        lines.push(line);
    }
    let names: Vec<ByteArray> = actions
        .iter()
        .map(|action| ByteArray::from(action.action.as_str()))
        .collect();
    let field = |name, kind, dictionary| Field {
        name,
        kind,
        optional: false,
        dictionary,
    };
    let fields = [
        field("from", Kind::Id, false),
        field("to", Kind::Id, false),
        field("action", Kind::Text, true),
        field("line", Kind::Int32, true),
    ];
    let file = dir.join(STEPS_FILE);
    table::write(&file, &fields, edges.len(), |column, rows, batch| {
        if crate::trace::interrupted() {
            return Err(STOPPED.into());
        }
        let first = rows.start;
        for (at, edge) in edges[rows].iter().enumerate() {
            let action = edge[2];
            if column >= 2 && action >= actions.len() {
                let step = first + at;
                return Err(format!(
                    "step {step} has action {action}, which is not listed"
                ));
            }
            match column {
                0 | 1 => batch.int32.push(edge[column] as u32 as i32),
                2 => batch.text.push(names[action].clone()),
                _ => batch.int32.push(lines[action]),
            }
        }
        Ok(())
    })
}
