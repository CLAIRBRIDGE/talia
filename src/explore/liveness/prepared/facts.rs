use super::*;
use crate::explore::worker_panic::LockAny;
use std::sync::Mutex;

pub(super) fn step_row<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    steps: &[(ExpressionRef<'a>, bool)],
    before: &State<'a>,
    after: &State<'a>,
) -> (Vec<u64>, Vec<(usize, RuntimeError)>) {
    let mut row = vec![0u64; steps.len().div_ceil(64)];
    let mut faults = Vec::new();
    let store = FormulaStore::new(explorer, scenario);
    for (column, (expression, inner)) in steps.iter().enumerate() {
        match store.eval_step(expression, before, after) {
            Ok(value) => {
                if value == *inner {
                    row[column / 64] |= 1 << (column % 64);
                }
            }
            Err(error) => faults.push((column, error)),
        }
    }
    (row, faults)
}

pub(in crate::explore) struct EdgeStep<'x, 'a> {
    pub source: usize,
    pub t: u32,
    pub before: &'x State<'a>,
    pub after: &'x State<'a>,
    pub encoded_after: &'x EncodedState,
    pub instances: &'x [ActionInstance<'a>],
    pub label: Option<u32>,
    pub changes_state: bool,
    pub into_stopped: bool,
    pub concrete: Option<&'x EncodedState>,
}

pub(in crate::explore) struct EdgeBuilder<'a> {
    scenario: String,
    steps: Vec<(ExpressionRef<'a>, bool)>,
    words: usize,
    wide: bool,
    rows: bool,
    permute: bool,
    view: bool,
    variables: usize,
    instances: Vec<ActionInstance<'a>>,
    faults: Mutex<Vec<(usize, (usize, u32), RuntimeError)>>,
    resolved: Vec<std::sync::atomic::AtomicBool>,
    peak: std::sync::atomic::AtomicUsize,
}

pub(in crate::explore::liveness) struct Facts {
    pub flags: u64,
    pub label: Option<u32>,
    pub row: Vec<u64>,
    pub faulty: Vec<u64>,
    pub rows: Option<RowFacts>,
    pub rows_raw: Option<Vec<u8>>,
}

pub(in crate::explore::liveness) struct RowFacts {
    pub changed: Vec<bool>,
    pub matched: Vec<usize>,
    pub concrete: Option<Vec<u8>>,
}

impl<'a> PreparedAtoms<'a> {
    pub(in crate::explore) fn edge_builder(
        &self,
        conditions: &[FairCondition<'a>],
        rows: bool,
        variables: usize,
    ) -> EdgeBuilder<'a> {
        EdgeBuilder {
            scenario: self.scenario.clone(),
            steps: self.steps.clone(),
            words: self.step_bits.len(),
            wide: self.wide,
            rows,
            permute: false,
            view: rows,
            variables,
            instances: conditions
                .iter()
                .map(|condition| ActionInstance {
                    symbol: condition.target,
                    arguments: condition.arguments.clone(),
                })
                .collect(),
            faults: Mutex::new(Vec::new()),
            resolved: (0..self.steps.len())
                .map(|_| std::sync::atomic::AtomicBool::new(false))
                .collect(),
            peak: std::sync::atomic::AtomicUsize::new(0),
        }
    }
}

impl<'a> EdgeBuilder<'a> {
    pub(in crate::explore) fn standalone(
        scenario: &str,
        conditions: &[FairCondition<'a>],
        variables: usize,
        view: bool,
        symmetric: bool,
    ) -> Self {
        Self {
            scenario: scenario.to_string(),
            steps: Vec::new(),
            words: 0,
            wide: conditions.len() > TAKEN_BITS,
            rows: true,
            permute: symmetric,
            view,
            variables,
            instances: conditions
                .iter()
                .map(|condition| ActionInstance {
                    symbol: condition.target,
                    arguments: condition.arguments.clone(),
                })
                .collect(),
            faults: Mutex::new(Vec::new()),
            resolved: Vec::new(),
            peak: std::sync::atomic::AtomicUsize::new(0),
        }
    }

    pub(in crate::explore::liveness) fn permutes(&self) -> bool {
        self.permute
    }

    pub(in crate::explore) fn payload(
        &self,
        explorer: &Explorer<'a>,
        conditions: &[FairCondition<'a>],
        step: &EdgeStep<'_, 'a>,
        cache: &mut fairness_cache::Successors,
    ) -> Result<Box<[u8]>, RuntimeError> {
        let changed_variables: Vec<bool> = step
            .before
            .0
            .iter()
            .zip(&step.after.0)
            .map(|(before, after)| before != after)
            .collect();
        let fairness_instances = matching_fairness_instances(
            explorer,
            &self.scenario,
            step.before,
            step.after,
            step.instances,
            conditions,
            step.source,
            step.encoded_after,
            cache,
        )?;
        let edge = GraphEdge {
            target: 0,
            transition: step.label,
            changes_state: step.changes_state,
            changed_variables,
            fairness_instances,
            concrete_successor: None,
            permutation: 0,
        };
        let mut flags = u64::from(step.changes_state);
        let mut matched = vec![0u64; conditions.len().div_ceil(64)];
        for (index, condition) in conditions.iter().enumerate() {
            if components::row_matches(&edge, condition) {
                if !self.wide {
                    flags |= 1 << (1 + condition.position);
                }
                matched[index / 64] |= 1 << (index % 64);
            }
        }
        let (row, faults) = if step.changes_state && !step.into_stopped && !self.steps.is_empty() {
            step_row(
                explorer,
                &self.scenario,
                &self.steps,
                step.before,
                step.after,
            )
        } else {
            (vec![0u64; self.words], Vec::new())
        };
        let mut faulty = vec![0u64; self.words];
        if !faults.is_empty() {
            let mut kept = self.faults.lock_any();
            for (column, error) in faults {
                faulty[column / 64] |= 1 << (column % 64);
                if !self.resolved[column].load(std::sync::atomic::Ordering::Relaxed) {
                    kept.push((column, (step.source, step.t), error));
                }
            }
            self.peak
                .fetch_max(kept.len(), std::sync::atomic::Ordering::Relaxed);
        }
        let mut bytes = Vec::with_capacity(12 + 16 * self.words);
        bytes.extend_from_slice(&flags.to_le_bytes());
        bytes.extend_from_slice(&step.label.map_or(0, |label| label + 1).to_le_bytes());
        for word in row.iter().chain(&faulty) {
            bytes.extend_from_slice(&word.to_le_bytes());
        }
        if self.rows {
            let mut changed = vec![0u64; self.variables.div_ceil(64)];
            for (index, _) in edge
                .changed_variables
                .iter()
                .enumerate()
                .filter(|(_, c)| **c)
            {
                changed[index / 64] |= 1 << (index % 64);
            }
            for word in changed.iter().chain(&matched) {
                bytes.extend_from_slice(&word.to_le_bytes());
            }
            let concrete = if self.permute {
                Some(step.encoded_after)
            } else {
                step.concrete
            };
            match concrete {
                Some(concrete) => {
                    let concrete = concrete.as_bytes();
                    bytes.extend_from_slice(&(concrete.len() as u32 + 1).to_le_bytes());
                    bytes.extend_from_slice(concrete);
                }
                None => bytes.extend_from_slice(&0u32.to_le_bytes()),
            }
        }
        Ok(bytes.into_boxed_slice())
    }

    pub(in crate::explore::liveness) fn parse(&self, payload: &[u8]) -> Option<Facts> {
        let base = 12 + 16 * self.words;
        if payload.len() < base {
            return None;
        }
        let word = |at: usize| u64::from_le_bytes(payload[at..at + 8].try_into().unwrap());
        let label = u32::from_le_bytes(payload[8..12].try_into().unwrap());
        let rows = if self.rows {
            let (changed_words, matched_words) = (
                self.variables.div_ceil(64),
                self.instances.len().div_ceil(64),
            );
            let at = base + 8 * (changed_words + matched_words);
            if payload.len() < at + 4 {
                return None;
            }
            let length = u32::from_le_bytes(payload[at..at + 4].try_into().unwrap()) as usize;
            if payload.len() != at + 4 + length.saturating_sub(1) {
                return None;
            }
            let bit = |first: usize, index: usize| {
                word(first + 8 * (index / 64)) >> (index % 64) & 1 == 1
            };
            Some(RowFacts {
                changed: (0..self.variables).map(|i| bit(base, i)).collect(),
                matched: (0..self.instances.len())
                    .filter(|i| bit(base + 8 * changed_words, *i))
                    .collect(),
                concrete: (length > 0).then(|| payload[at + 4..].to_vec()),
            })
        } else if payload.len() != base {
            return None;
        } else {
            None
        };
        Some(Facts {
            flags: word(0),
            label: label.checked_sub(1),
            row: (0..self.words).map(|i| word(12 + 8 * i)).collect(),
            faulty: (0..self.words)
                .map(|i| word(12 + 8 * self.words + 8 * i))
                .collect(),
            rows,
            rows_raw: self.rows.then(|| payload[base..].to_vec()),
        })
    }

    pub(in crate::explore::liveness) fn graph_edge(
        &self,
        facts: &Facts,
        target: u32,
        permutation: u16,
    ) -> Option<GraphEdge<'a>> {
        let rows = facts.rows.as_ref()?;
        let mut fairness_instances: Vec<ActionInstance<'a>> = Vec::new();
        for index in &rows.matched {
            let instance = &self.instances[*index];
            if !fairness_instances.contains(instance) {
                fairness_instances.push(instance.clone());
            }
        }
        Some(GraphEdge {
            target,
            transition: facts.label,
            changes_state: facts.flags & 1 == 1,
            changed_variables: rows.changed.clone(),
            fairness_instances,
            concrete_successor: rows
                .concrete
                .as_deref()
                .filter(|_| !self.permute || self.view)
                .map(EncodedState::from_slice),
            permutation,
        })
    }

    pub(super) fn errors(&self, faulty: &[u64], key: (usize, u32)) -> Vec<(usize, RuntimeError)> {
        if faulty.iter().all(|word| *word == 0) {
            return Vec::new();
        }
        let mut kept = self.faults.lock_any();
        let found = kept
            .iter()
            .filter(|(column, at, _)| *at == key && faulty[column / 64] >> (column % 64) & 1 == 1)
            .map(|(column, _, error)| (*column, error.clone()))
            .collect();
        kept.retain(|(_, at, _)| *at != key);
        found
    }

    pub(super) fn resolve(&self, column: usize) {
        self.resolved[column].store(true, std::sync::atomic::Ordering::Relaxed);
        self.faults.lock_any().retain(|(c, _, _)| *c != column);
    }

    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    pub(in crate::explore) fn report_faults(&self, level: usize) {
        crate::observe::engine_event("edge_faults", || {
            let kept = self.faults.lock_any();
            let bytes: usize = kept
                .iter()
                .map(|(_, _, error)| {
                    std::mem::size_of::<(usize, (usize, u32), RuntimeError)>()
                        + error.message.capacity()
                        + error.source.file.capacity()
                })
                .sum();
            serde_json::json!({
                "level": level,
                "entries": kept.len(),
                "peak": self.peak.load(std::sync::atomic::Ordering::Relaxed),
                "bytes": bytes,
            })
        });
    }

    #[cfg(test)]
    fn kept_faults(&self) -> usize {
        self.faults.lock_any().len()
    }
}

impl<'a> PreparedAtoms<'a> {
    pub(in crate::explore::liveness) fn publish_payload(
        &mut self,
        builder: &EdgeBuilder<'a>,
        (source, t, edge_id): (usize, u32, usize),
        target: u32,
        into_stopped: bool,
        facts: &Facts,
    ) {
        let (row, faults) = if into_stopped {
            (vec![0u64; facts.row.len()], Vec::new())
        } else {
            (
                facts.row.clone(),
                builder.errors(&facts.faulty, (source, t)),
            )
        };
        for (column, _) in &faults {
            if self.step_faults[*column].is_none() {
                builder.resolve(*column);
            }
        }
        self.publish_facts(
            edge_id,
            (Some(source), target, facts.label),
            facts.flags,
            &row,
            faults,
            facts.rows_raw.as_deref(),
        );
    }
}

#[cfg(test)]
#[path = "facts_tests.rs"]
mod tests;
