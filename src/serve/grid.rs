#![cfg_attr(not(test), allow(dead_code))]

#[path = "grid_axes.rs"]
mod axes;
#[path = "grid_build.rs"]
mod build;
#[path = "grid_folder.rs"]
mod folder;
#[path = "grid_send.rs"]
mod send;
#[cfg(test)]
#[path = "grid_tests.rs"]
pub(super) mod tests;
#[path = "grid_value.rs"]
mod value;

use serde::Deserialize;
use std::collections::HashMap;
use value::{Json, format_value, object, stringify};

const MAX_VALUES: usize = 8;
const CHOICE_PATHS: usize = 24;
const CHOICE_STATES: usize = 2000;
const CHOICE_EDGES: usize = 4000;
const ABSENT: u32 = u32::MAX;

#[derive(Deserialize)]
pub(crate) struct Graph {
    variables: Vec<String>,
    paths: Vec<GraphPath>,
    values: Vec<Vec<Json>>,
    states: Vec<Vec<Option<u32>>>,
    initial: Vec<u64>,
    actions: Vec<GraphAction>,
    edges: Vec<u64>,
}

#[derive(Deserialize)]
struct GraphPath {
    variable: usize,
    steps: Vec<Json>,
}

#[derive(Deserialize)]
struct GraphAction {
    action: Option<String>,
}

enum Step {
    Key { key: Json, text: String },
    Field { record: String, field: String },
}

impl Step {
    fn of(step: &Json) -> Self {
        if let Some(key) = step.get("key") {
            return Self::Key {
                key: key.clone(),
                text: stringify(key),
            };
        }
        let text = |name| {
            step.get(name)
                .map_or_else(|| "undefined".to_owned(), format_value)
        };
        Self::Field {
            record: text("record"),
            field: text("field"),
        }
    }
}

impl PartialEq for Step {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Key { text: a, .. }, Self::Key { text: b, .. }) => a == b,
            (
                Self::Field {
                    record: a,
                    field: f,
                },
                Self::Field {
                    record: b,
                    field: g,
                },
            ) => a == b && f == g,
            _ => false,
        }
    }
}

static NULL: Json = Json::Null;

struct Edge {
    from: u32,
    to: u32,
    action: u32,
}

pub(crate) struct GridData {
    names: Vec<String>,
    by_name: HashMap<String, usize>,
    texts: Vec<Vec<String>>,
    cells: Vec<Vec<u32>>,
    initial: Vec<bool>,
    edges: Vec<Edge>,
    actions: Vec<Option<String>>,
}

struct Column {
    name: usize,
    paths: Vec<usize>,
    depth: usize,
}

enum Memo {
    One(Vec<u32>),
    Many(HashMap<Vec<u32>, u32>),
}

const UNSEEN: u32 = u32::MAX - 1;

impl Memo {
    fn slot(cell: u32) -> usize {
        if cell == ABSENT { 0 } else { cell as usize + 1 }
    }

    fn get(&self, cells: &[u32]) -> Option<u32> {
        match self {
            Self::One(slots) => {
                let known = *slots.get(Self::slot(cells[0]))?;
                (known != UNSEEN).then_some(known)
            }
            Self::Many(map) => map.get(cells).copied(),
        }
    }

    fn insert(&mut self, cells: &[u32], text: u32) {
        match self {
            Self::One(slots) => {
                if let Some(known) = slots.get_mut(Self::slot(cells[0])) {
                    *known = text;
                }
            }
            Self::Many(map) => {
                map.insert(cells.to_vec(), text);
            }
        }
    }
}

struct Leaf<'a> {
    path: usize,
    value: &'a Json,
}

impl GridData {
    pub(crate) fn from_json(text: &str) -> Result<Self, String> {
        let graph: Graph = serde_json::from_str(text).map_err(|error| error.to_string())?;
        Ok(Self::new(&graph))
    }

    pub(crate) fn new(graph: &Graph) -> Self {
        let steps: Vec<Vec<Step>> = graph
            .paths
            .iter()
            .map(|path| path.steps.iter().map(Step::of).collect())
            .collect();
        let mut names: Vec<String> = Vec::new();
        let mut by_name: HashMap<String, usize> = HashMap::new();
        let mut columns: Vec<Column> = Vec::new();
        for (index, path) in graph.paths.iter().enumerate() {
            let mut name = graph
                .variables
                .get(path.variable)
                .map_or("undefined", String::as_str)
                .to_owned();
            let mut depth = 0;
            for step in &steps[index] {
                let Step::Key { key, .. } = step else { break };
                name.push_str(&format!("[{}]", format_value(key)));
                depth += 1;
            }
            let next = names.len();
            let id = *by_name.entry(name.clone()).or_insert(next);
            if id == next {
                names.push(name);
            }
            match columns.last_mut() {
                Some(last) if last.name == id => last.paths.push(index),
                _ => columns.push(Column {
                    name: id,
                    paths: vec![index],
                    depth,
                }),
            }
        }
        let count = graph.states.len();
        let mut texts: Vec<Vec<String>> = vec![Vec::new(); names.len()];
        let mut interned: Vec<HashMap<String, u32>> = vec![HashMap::new(); names.len()];
        let mut cells: Vec<Vec<u32>> = vec![vec![ABSENT; count]; names.len()];
        let mut column_texts: Vec<Vec<String>> = vec![Vec::new(); columns.len()];
        let mut memo: Vec<Memo> = columns
            .iter()
            .map(|column| match column.paths[..] {
                [path] => Memo::One(vec![UNSEEN; graph.values.get(path).map_or(0, Vec::len) + 1]),
                _ => Memo::Many(HashMap::new()),
            })
            .collect();
        let mut name_text: Vec<Vec<u32>> = vec![Vec::new(); columns.len()];
        let mut order: Vec<usize> = Vec::new();
        let mut seen = vec![false; names.len()];
        let mut key: Vec<u32> = Vec::new();
        let mut touched: Vec<usize> = Vec::new();
        let mut current: Vec<(usize, u32)> = vec![(0, ABSENT); names.len()];
        for (state, row) in graph.states.iter().enumerate() {
            for (at, column) in columns.iter().enumerate() {
                key.clear();
                key.extend(
                    column
                        .paths
                        .iter()
                        .map(|&path| row.get(path).copied().flatten().unwrap_or(ABSENT)),
                );
                let text = match memo[at].get(&key) {
                    Some(text) => text,
                    None => {
                        let text =
                            column_text(graph, &steps, column, &key).map_or(ABSENT, |text| {
                                column_texts[at].push(text);
                                name_text[at].push(UNSEEN);
                                column_texts[at].len() as u32 - 1
                            });
                        memo[at].insert(&key, text);
                        text
                    }
                };
                if text != ABSENT {
                    if current[column.name].1 == ABSENT {
                        touched.push(column.name);
                    }
                    current[column.name] = (at, text);
                }
            }
            for &name in &touched {
                let (at, text) = current[name];
                let slot = &mut name_text[at][text as usize];
                if *slot == UNSEEN {
                    let next = texts[name].len() as u32;
                    let words = &column_texts[at][text as usize];
                    *slot = *interned[name].entry(words.clone()).or_insert(next);
                    if *slot == next {
                        texts[name].push(words.clone());
                    }
                }
                cells[name][state] = *slot;
                current[name] = (0, ABSENT);
                if !seen[name] {
                    seen[name] = true;
                    order.push(name);
                }
            }
            touched.clear();
        }
        let rank: Vec<usize> = {
            let mut rank = vec![usize::MAX; names.len()];
            for (place, &name) in order.iter().enumerate() {
                rank[name] = place;
            }
            rank
        };
        let mut ids: Vec<usize> = (0..names.len()).collect();
        ids.sort_by_key(|&id| (rank[id], id));
        let names: Vec<String> = ids.iter().map(|&id| names[id].clone()).collect();
        let by_name = names
            .iter()
            .enumerate()
            .map(|(id, name)| (name.clone(), id))
            .collect();
        let texts = ids
            .iter()
            .map(|&id| std::mem::take(&mut texts[id]))
            .collect();
        let cells = ids
            .iter()
            .map(|&id| std::mem::take(&mut cells[id]))
            .collect();
        let mut initial = vec![false; count];
        for &id in &graph.initial {
            if let Some(slot) = usize::try_from(id).ok().and_then(|id| initial.get_mut(id)) {
                *slot = true;
            }
        }
        let state = |id: u64| {
            u32::try_from(id)
                .ok()
                .filter(|&id| (id as usize) < count)
                .unwrap_or(ABSENT)
        };
        let edges = graph
            .edges
            .as_chunks::<3>()
            .0
            .iter()
            .map(|triple| Edge {
                from: state(triple[0]),
                to: state(triple[1]),
                action: u32::try_from(triple[2])
                    .ok()
                    .filter(|&action| (action as usize) < graph.actions.len())
                    .unwrap_or(ABSENT),
            })
            .collect();
        let actions = graph
            .actions
            .iter()
            .map(|action| action.action.clone())
            .collect();
        Self {
            names,
            by_name,
            texts,
            cells,
            initial,
            edges,
            actions,
        }
    }

    fn state_count(&self) -> usize {
        self.initial.len()
    }

    fn column(&self, name: &str) -> Option<usize> {
        self.by_name.get(name).copied()
    }

    fn at(&self, name: Option<usize>, state: usize) -> u32 {
        name.map_or(ABSENT, |name| self.cells[name][state])
    }

    fn text(&self, name: Option<usize>, id: u32) -> &str {
        match name {
            Some(name) if id != ABSENT => &self.texts[name][id as usize],
            _ => "undefined",
        }
    }

    fn action(&self, edge: &Edge) -> Option<&str> {
        let action = self.actions.get(edge.action as usize)?;
        action.as_deref()
    }

    pub(crate) fn candidates(&self) -> Vec<String> {
        self.candidate_columns()
            .into_iter()
            .map(|name| self.names[name].clone())
            .collect()
    }

    fn candidate_columns(&self) -> Vec<usize> {
        (0..self.names.len())
            .filter(|&name| (2..=MAX_VALUES).contains(&self.texts[name].len()))
            .collect()
    }
}

fn column_text(
    graph: &Graph,
    steps: &[Vec<Step>],
    column: &Column,
    cells: &[u32],
) -> Option<String> {
    let leaves: Vec<Leaf> = column
        .paths
        .iter()
        .zip(cells)
        .filter(|&(_, &cell)| cell != ABSENT)
        .map(|(&path, &cell)| Leaf {
            path,
            value: graph
                .values
                .get(path)
                .and_then(|values| values.get(cell as usize))
                .unwrap_or(&NULL),
        })
        .collect();
    if leaves.is_empty() {
        return None;
    }
    let value = rebuild(steps, &leaves, column.depth);
    match &value {
        Json::Array(_) => None,
        Json::Object(_) if value.get("map").is_some() => None,
        _ => Some(format_value(&value)),
    }
}

fn step_at<'s>(steps: &'s [Vec<Step>], leaf: &Leaf, depth: usize) -> Option<&'s Step> {
    steps[leaf.path].get(depth)
}

fn rebuild(steps: &[Vec<Step>], leaves: &[Leaf], depth: usize) -> Json {
    let Some(step) = step_at(steps, &leaves[0], depth) else {
        return leaves[0].value.clone();
    };
    let mut groups: Vec<&[Leaf]> = Vec::new();
    let mut start = 0;
    for at in 1..leaves.len() {
        let first = step_at(steps, &leaves[start], depth);
        let same =
            matches!((first, step_at(steps, &leaves[at], depth)), (Some(a), Some(b)) if a == b);
        if !same {
            groups.push(&leaves[start..at]);
            start = at;
        }
    }
    groups.push(&leaves[start..]);
    match step {
        Step::Key { .. } => {
            let entries = groups.iter().map(|group| {
                let key = match step_at(steps, &group[0], depth) {
                    Some(Step::Key { key, .. }) => key.clone(),
                    _ => Json::Null,
                };
                object(vec![
                    ("key".to_owned(), key),
                    ("value".to_owned(), rebuild(steps, group, depth + 1)),
                ])
            });
            Json::Object(vec![("map".to_owned(), Json::Array(entries.collect()))])
        }
        Step::Field { record, .. } => {
            let fields = groups.iter().map(|group| {
                let field = match step_at(steps, &group[0], depth) {
                    Some(Step::Field { field, .. }) => field.clone(),
                    _ => "undefined".to_owned(),
                };
                (field, rebuild(steps, group, depth + 1))
            });
            Json::Object(vec![
                ("record".to_owned(), Json::String(record.clone())),
                ("fields".to_owned(), object(fields.collect())),
            ])
        }
    }
}
