use super::*;
use crate::budget::{Action, Path, Step, json_len};

#[path = "graph_capture_merge.rs"]
mod capture_merge;
pub(super) use capture_merge::{Omitted, RowMaps, merge};

pub(super) const PAYLOAD_PREFIX: usize = 4;

pub(super) fn edge_payload(label: u32) -> [u8; PAYLOAD_PREFIX] {
    label.to_le_bytes()
}

fn payload_label(payload: &[u8]) -> Result<u32, String> {
    payload
        .first_chunk::<PAYLOAD_PREFIX>()
        .map(|bytes| u32::from_le_bytes(*bytes))
        .ok_or_else(|| {
            format!(
                "graph capture: an edge payload of {} bytes has no label",
                payload.len()
            )
        })
}

fn stored_states(graph: &Graph<'_>) -> usize {
    graph.states.len()
}

pub(super) struct Capture {
    variables: Vec<(String, usize)>,
    path_ids: BTreeMap<Path, u32>,
    paths: Vec<Path>,
    values: Vec<BTreeMap<trace::Value, u32>>,
    cells: Vec<(u32, u32)>,
    ends: Vec<usize>,
    kept: Vec<bool>,
    before: BTreeSet<(u32, u32)>,
    label_actions: HashMap<u32, u32>,
    action_ids: BTreeMap<Action, u32>,
    actions: Vec<Action>,
    edges: Vec<[u32; 3]>,
    edge_labels: Vec<u32>,
    edge_set: HashSet<[u32; 3]>,
    unordered_sources: bool,
    bytes: usize,
    limit: Option<usize>,
    over: bool,
}

impl Capture {
    pub(super) fn bytes(&self) -> usize {
        self.cells.len() * std::mem::size_of::<(u32, u32)>()
            + self.ends.len() * std::mem::size_of::<usize>()
            + self.kept.len()
            + self.edges.len() * std::mem::size_of::<[u32; 3]>()
            + self.edge_labels.len() * std::mem::size_of::<u32>()
            + super::visited::hash_allocated_bytes::<[u32; 3]>(self.edge_set.capacity())
    }

    pub(super) fn parts(&self) -> serde_json::Value {
        serde_json::json!({
            "capture_cells": self.cells.capacity() * std::mem::size_of::<(u32, u32)>(),
            "capture_ends": self.ends.capacity() * std::mem::size_of::<usize>(),
            "capture_kept": self.kept.capacity(),
            "capture_edges": self.edges.capacity() * std::mem::size_of::<[u32; 3]>(),
            "capture_edge_labels": self.edge_labels.capacity() * std::mem::size_of::<u32>(),
            "capture_edge_set": self.edge_set.capacity() * (std::mem::size_of::<[u32; 3]>() + 1),
            "capture_edge_count": self.edges.len(),
            "capture_states": self.ends.len(),
        })
    }

    pub(super) fn successors(&self, from: usize, label: u32) -> Vec<usize> {
        let from = from as u32;
        let by_label = self
            .edges
            .iter()
            .zip(&self.edge_labels)
            .filter(|([source, _, _], kept)| *source == from && **kept == label)
            .map(|([_, to, _], _)| *to as usize)
            .collect::<Vec<_>>();
        if !by_label.is_empty() {
            return by_label;
        }
        let Some(action) = self.label_actions.get(&label) else {
            return Vec::new();
        };
        self.edges
            .iter()
            .filter(|[source, _, kept]| *source == from && kept == action)
            .map(|[_, to, _]| *to as usize)
            .collect()
    }

    pub(super) fn finish(&mut self) {
        self.edge_set = HashSet::default();
    }

    pub(super) fn new(explorer: &Explorer<'_>, limit: Option<usize>) -> Self {
        let mut variables: Vec<(String, usize)> = explorer
            .model
            .states
            .iter()
            .enumerate()
            .map(|(position, symbol)| {
                let name = &explorer.model.symbol(*symbol).source_name;
                (explorer.checked.names.display(name).to_owned(), position)
            })
            .collect();
        variables.sort();
        Self::empty(variables, limit)
    }

    pub(super) fn collecting(&self) -> bool {
        !self.over
    }

    pub(super) fn resolved_edge<'a>(
        &mut self,
        explorer: &Explorer<'a>,
        labels: &[TransitionLabel<'a>],
        source: u32,
        target: u32,
        payload: &[u8],
    ) -> Result<(), String> {
        if self.over {
            return Ok(());
        }
        let label = payload_label(payload)?;
        let (from, to) = (source, target);
        if from as usize >= self.ends.len() || to as usize >= self.ends.len() {
            return Err(format!(
                "graph capture: edge {from} -> {to} names a state after the {} captured",
                self.ends.len()
            ));
        }
        if label as usize >= labels.len() {
            return Err(format!("graph capture: label {label} is not interned"));
        }
        self.edge(explorer, labels, from as usize, to as usize, label);
        Ok(())
    }

    pub(super) fn stopped_state(&mut self) {
        if self.over {
            return;
        }
        self.kept.push(false);
        self.ends.push(self.cells.len());
    }

    pub(super) fn state<'a>(&mut self, explorer: &Explorer<'a>, state: &State<'a>) {
        if self.over {
            return;
        }
        let start = self.cells.len();
        self.kept.push(true);
        let mut steps = Vec::new();
        for variable in 0..self.variables.len() {
            let mut value = trace_value(explorer, &state.0[self.variables[variable].1]);
            trace::translate_value_names(&mut value, &explorer.checked.names);
            self.walk(variable, value, &mut steps);
        }
        for pair in self.cells[start..].windows(2) {
            let (a, b) = (pair[0].0, pair[1].0);
            if self.paths[a as usize].variable == self.paths[b as usize].variable {
                self.before.insert((a, b));
            }
        }
        self.ends.push(self.cells.len());
        self.bytes += 1 + 2 * (self.cells.len() - start);
        self.check();
    }

    pub(super) fn edge<'a>(
        &mut self,
        explorer: &Explorer<'a>,
        labels: &[TransitionLabel<'a>],
        from: usize,
        to: usize,
        label: u32,
    ) {
        if self.over || !self.kept[from] || !self.kept[to] {
            return;
        }
        let action = *self.label_actions.entry(label).or_insert_with(|| {
            let label = &labels[label as usize];
            let action = Action {
                action: explorer
                    .checked
                    .names
                    .display(label.action_name(explorer))
                    .into(),
                line: label.source.line,
            };
            let next = self.actions.len() as u32;
            *self.action_ids.entry(action.clone()).or_insert_with(|| {
                self.actions.push(action);
                next
            })
        });
        let id = |state: usize| u32::try_from(state).expect("native state count exceeds u32");
        self.record_edge([id(from), id(to), action], label);
    }

    fn record_edge(&mut self, edge: [u32; 3], label: u32) {
        if !self.unordered_sources
            && let Some(previous) = self.edges.last()
        {
            if previous[0] > edge[0] {
                if self.edge_set.len() != self.edges.len() {
                    self.edge_set.clear();
                    self.edge_set.extend(self.edges.iter().copied());
                }
                self.unordered_sources = true;
            } else if previous[0] != edge[0] {
                if self.edge_set.capacity() > self.edge_set.len().saturating_mul(4).max(32) {
                    self.edge_set = HashSet::default();
                } else {
                    self.edge_set.clear();
                }
            }
        }
        if !self.edge_set.insert(edge) {
            return;
        }
        self.edges.push(edge);
        self.edge_labels.push(label);
        self.bytes += 6;
        self.check();
    }

    fn walk(&mut self, variable: usize, value: trace::Value, steps: &mut Vec<Step>) {
        match value {
            trace::Value::Map(entries) if !entries.is_empty() => {
                for (key, value) in entries {
                    steps.push(Step::Key { key });
                    self.walk(variable, value, steps);
                    steps.pop();
                }
            }
            trace::Value::Record(record, fields) if !fields.is_empty() => {
                for (field, value) in fields {
                    steps.push(Step::Field {
                        record: record.clone(),
                        field,
                    });
                    self.walk(variable, value, steps);
                    steps.pop();
                }
            }
            leaf => self.leaf(variable, steps, leaf),
        }
    }

    fn leaf(&mut self, variable: usize, steps: &[Step], value: trace::Value) {
        let path = Path {
            variable,
            steps: steps.to_vec(),
        };
        let path = match self.path_ids.get(&path) {
            Some(id) => *id,
            None => {
                let id = self.paths.len() as u32;
                self.bytes += json_len(&path) + 1;
                self.path_ids.insert(path.clone(), id);
                self.paths.push(path);
                self.values.push(BTreeMap::new());
                id
            }
        };
        let values = &mut self.values[path as usize];
        let next = values.len() as u32;
        let index = match values.get(&value) {
            Some(index) => *index,
            None => {
                self.bytes += json_len(&value) + 1;
                values.insert(value, next);
                next
            }
        };
        self.cells.push((path, index));
    }

    fn check(&mut self) {
        if self.limit.is_some_and(|limit| self.bytes > limit) {
            *self = Self {
                over: true,
                ..Self::empty(std::mem::take(&mut self.variables), self.limit)
            };
        }
    }

    fn empty(variables: Vec<(String, usize)>, limit: Option<usize>) -> Self {
        Self {
            variables,
            path_ids: BTreeMap::new(),
            paths: Vec::new(),
            values: Vec::new(),
            cells: Vec::new(),
            ends: Vec::new(),
            kept: Vec::new(),
            before: BTreeSet::new(),
            label_actions: HashMap::default(),
            action_ids: BTreeMap::new(),
            actions: Vec::new(),
            edges: Vec::new(),
            edge_labels: Vec::new(),
            edge_set: HashSet::default(),
            unordered_sources: false,
            bytes: 0,
            limit,
            over: false,
        }
    }
}

#[cfg(test)]
#[path = "graph_capture_tests.rs"]
mod graph_capture_tests;
