use super::*;
use crate::explore::storage::FixedColumn;
mod extras;
mod facts;
mod read;
pub(in crate::explore) use facts::{EdgeBuilder, EdgeStep};
pub(in crate::explore) use read::keep_rows_for_check;
pub(super) use read::{cross_check, prepared_steps, prepared_values, step_error};

pub(in crate::explore) struct PreparedAtoms<'a> {
    scenario: String,
    literals: Vec<ExpressionRef<'a>>,
    columns: HashMap<ExpressionRef<'a>, usize>,
    bits: Vec<FixedColumn<8>>,
    faulty: Vec<bool>,
    states: usize,
    broken: bool,
    steps: Vec<(ExpressionRef<'a>, bool)>,
    step_columns: HashMap<(ExpressionRef<'a>, bool), usize>,
    step_bits: Vec<FixedColumn<8>>,
    step_faults: Vec<Option<(usize, RuntimeError)>>,
    edges: usize,
    fault: Option<String>,
    edge_rows: FixedColumn<8>,
    edge_flags: FixedColumn<8>,
    wide: bool,
    extras: Option<extras::Extras<'a>>,
    ready: Option<Result<(), String>>,
    literals_after_search: bool,
    stack_budget: usize,
    cache: std::sync::Mutex<edge_log::BlockCache>,
    read_fault: std::sync::Mutex<Option<String>>,
    log: edge_log::EdgeLog,
}

pub(super) const FAULT: &str = "fault: ";

pub(in crate::explore) const TAKEN_BITS: usize = 63;

mod prepare;
pub(in crate::explore) use prepare::prepare_atoms;

fn stack_budget(options: &Options) -> usize {
    const MIB: usize = 1024 * 1024;
    if let Some(bytes) = std::env::var("TALIA_LIVENESS_STACK_BYTES")
        .ok()
        .and_then(|value| value.parse::<usize>().ok())
    {
        return bytes;
    }
    options.memory_limit_mb.map_or(256 * MIB, |mb| {
        (mb.saturating_mul(MIB) / 16).clamp(MIB, 256 * MIB)
    })
}

fn push_row(
    files: &mut [FixedColumn<8>],
    row: &[u64],
    log: &mut edge_log::EdgeLog,
    fault: &mut Option<String>,
    id: usize,
) {
    if fault.is_some() || files.is_empty() {
        return;
    }
    let pushed = log.reserve(8 * files.len() as u64, id).and_then(|()| {
        files
            .iter_mut()
            .zip(row)
            .try_for_each(|(file, word)| file.push(word.to_le_bytes()))
    });
    if let Err(error) = pushed {
        *fault = Some(error);
    }
}

impl<'a> PreparedAtoms<'a> {
    fn note_broken(&self, kind: &str, got: usize, expected: usize) {
        if !self.broken {
            crate::observe::engine_event("liveness_publish_broken", || {
                serde_json::json!({ "kind": kind, "got": got, "expected": expected,
                                    "states": self.states, "edges": self.edges })
            });
        }
    }

    pub(in crate::explore) fn publish(
        &mut self,
        explorer: &Explorer<'a>,
        id: usize,
        state: &EncodedState,
    ) {
        if self.broken || id != self.states {
            self.note_broken("state", id, self.states);
            self.broken = true;
            return;
        }
        self.states += 1;
        if self.literals.is_empty() {
            return;
        }
        let state = state.decode_in(explorer);
        let store = FormulaStore::new(explorer, &self.scenario);
        let mut row = vec![0u64; self.bits.len()];
        for (column, expression) in self.literals.iter().enumerate() {
            match store.eval(expression, Some(&state)) {
                Ok(Value::Bool(true)) => row[column / 64] |= 1 << (column % 64),
                Ok(Value::Bool(false)) => {}
                _ => self.faulty[column] = true,
            }
        }
        push_row(&mut self.bits, &row, &mut self.log, &mut self.fault, id);
    }

    pub(in crate::explore) fn publish_edge(
        &mut self,
        explorer: &Explorer<'a>,
        id: usize,
        source: Option<usize>,
        edge: &GraphEdge<'a>,
        conditions: &[FairCondition<'a>],
        step: Option<(&EncodedState, &EncodedState)>,
    ) {
        if self.broken || id != self.edges {
            self.note_broken("edge", id, self.edges);
            self.broken = true;
            return;
        }
        let mut flags = u64::from(edge.changes_state);
        if !self.wide {
            for condition in conditions {
                if components::row_matches(edge, condition) {
                    flags |= 1 << (1 + condition.position);
                }
            }
        }
        let (row, faults) = match step {
            Some((before, after)) if !self.steps.is_empty() => facts::step_row(
                explorer,
                &self.scenario,
                &self.steps,
                &before.decode_in(explorer),
                &after.decode_in(explorer),
            ),
            _ => (vec![0u64; self.step_bits.len()], Vec::new()),
        };
        let at = (source, edge.target, edge.transition);
        self.publish_facts(id, at, flags, &row, faults, None);
    }

    pub(super) fn publish_facts(
        &mut self,
        id: usize,
        (source, target, transition): (Option<usize>, u32, Option<u32>),
        flags: u64,
        row: &[u64],
        faults: Vec<(usize, RuntimeError)>,
        record: Option<&[u8]>,
    ) {
        if self.broken || id != self.edges {
            self.note_broken("edge_facts", id, self.edges);
            self.broken = true;
            return;
        }
        self.edges += 1;
        if let Some(extras) = self.extras.as_mut() {
            match record {
                Some(record) => extras.push(id, record),
                None => {
                    let empty = extras.empty_record();
                    extras.push(id, &empty);
                }
            }
        }
        if let Some(source) = source {
            self.log.push(source, id, target as usize, flags);
        }
        let mut edge_row = [0u8; 8];
        edge_row[..4].copy_from_slice(&target.to_le_bytes());
        edge_row[4..].copy_from_slice(&transition.map_or(0, |label| label + 1).to_le_bytes());
        let pushed = self
            .log
            .reserve(16, id)
            .and_then(|()| self.edge_rows.push(edge_row))
            .and_then(|()| self.edge_flags.push(flags.to_le_bytes()));
        if let Err(error) = pushed
            && self.fault.is_none()
        {
            self.fault = Some(error);
        }
        if self.steps.is_empty() {
            self.note_edge(id, (source, target, transition), flags, &[]);
            return;
        }
        for (column, error) in faults {
            self.step_faults[column].get_or_insert((id, error));
        }
        self.note_edge(id, (source, target, transition), flags, row);
        push_row(&mut self.step_bits, row, &mut self.log, &mut self.fault, id);
    }

    fn note_edge(
        &self,
        id: usize,
        (source, target, label): (Option<usize>, u32, Option<u32>),
        flags: u64,
        steps: &[u64],
    ) {
        static FACTS: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        if *FACTS.get_or_init(|| crate::test_hook!(os "LIVENESS_EDGE_FACTS").is_some()) {
            crate::observe::engine_event("liveness_published_edge", || {
                serde_json::json!({
                    "edge": id,
                    "source": source,
                    "target": target,
                    "label": label,
                    "flags": flags,
                    "steps": steps,
                })
            });
        }
    }

    pub(in crate::explore) fn end_level(&mut self, end: usize, stop: &dyn Fn() -> bool) -> bool {
        self.log.end_level(end, stop)
    }

    pub(in crate::explore) fn finish(
        &mut self,
        states: usize,
        first_stutter: usize,
        stopped: &HashSet<usize>,
        stop: &dyn Fn() -> bool,
    ) -> bool {
        self.log.finish(states, first_stutter, stopped, stop)
    }

    pub(in crate::explore) fn seal(&mut self, states: usize) {
        let ready = if self.wide {
            Err(format!("more than {TAKEN_BITS} fair conditions"))
        } else if self.broken {
            Err("a state or an edge was published out of ID order".into())
        } else if let Some(fault) = &self.fault {
            Err(fault.clone())
        } else if let Some(fault) = self.extras.as_ref().and_then(extras::Extras::fault) {
            Err(fault.to_string())
        } else if self.states != states {
            Err(format!(
                "{} states published, {states} in the graph",
                self.states
            ))
        } else {
            self.log.ready(states, self.edges)
        };
        crate::observe::engine_event(
            "liveness_seal",
            || serde_json::json!({ "states": states, "ready": ready.is_ok() }),
        );
        if let Some(extras) = &self.extras {
            crate::observe::engine_event("edge_rows", || {
                serde_json::json!({
                    "edges": self.edges,
                    "disk_bytes": extras.bytes(),
                    "ram_bytes": extras.memory_bytes(),
                })
            });
        }
        self.ready = Some(ready);
    }

    pub(super) fn not_ready(&self) -> Option<String> {
        match &self.ready {
            None => Some("the search did not end".into()),
            Some(Ok(())) => None,
            Some(Err(error)) => Some(error.clone()),
        }
    }

    pub(super) fn is_ready(&self) -> bool {
        matches!(self.ready, Some(Ok(())))
    }

    pub(super) fn folder(&self) -> &std::path::Path {
        self.log.folder()
    }

    pub(super) fn stack_budget(&self) -> usize {
        self.stack_budget
    }

    pub(in crate::explore) fn memory_bytes(&self) -> usize {
        let cache = self
            .cache
            .lock()
            .unwrap_or_else(|poison| poison.into_inner())
            .memory_bytes();
        self.log.memory_bytes()
            + cache
            + self.extras.as_ref().map_or(0, extras::Extras::memory_bytes)
            + self
                .bits
                .iter()
                .chain(&self.step_bits)
                .chain([&self.edge_rows, &self.edge_flags])
                .map(FixedColumn::memory_bytes)
                .sum::<usize>()
    }

    pub(in crate::explore) fn keep_extras(
        &mut self,
        conditions: &[FairCondition<'a>],
        variables: usize,
    ) -> bool {
        if self.wide || self.edges != 0 {
            return false;
        }
        match extras::Extras::create(self.log.folder(), conditions, variables) {
            Ok(extras) => {
                self.extras = Some(extras);
                true
            }
            Err(error) => {
                self.fault.get_or_insert(error);
                false
            }
        }
    }

    pub(in crate::explore) fn rebuilt_edge(&self, edge: u32) -> GraphEdge<'a> {
        let neutral = GraphEdge {
            target: 0,
            transition: None,
            changes_state: false,
            changed_variables: Vec::new(),
            fairness_instances: Vec::new(),
            concrete_successor: None,
            permutation: 0,
        };
        let Some(extras) = self.extras.as_ref() else {
            self.read_failed(format!(
                "the edge rows were dropped: no row for edge {edge}"
            ));
            return neutral;
        };
        let read = (|| -> Result<GraphEdge<'a>, String> {
            let (target, transition) = self.edge_row(edge)?;
            let flags = self.edge_flags(edge)?;
            let extra = extras.get(edge)?;
            Ok(GraphEdge {
                target,
                transition,
                changes_state: flags & 1 != 0,
                changed_variables: extra.changed,
                fairness_instances: extras.instances_of(&extra.matched),
                concrete_successor: extra.concrete.as_deref().map(EncodedState::from_slice),
                permutation: 0,
            })
        })();
        read.unwrap_or_else(|error| {
            self.read_failed(error);
            neutral
        })
    }

    pub(in crate::explore) fn has_extras(&self) -> bool {
        self.extras.is_some()
    }

    pub(in crate::explore) fn edges_published(&self) -> usize {
        self.edges
    }
}
