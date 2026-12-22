use super::*;
use std::cell::RefCell;

pub(in crate::explore) struct TlcViewRule {
    successors: HashMap<u32, Vec<bool>>,
    notes: RefCell<Vec<String>>,
}

impl TlcViewRule {
    pub(super) fn new() -> Self {
        Self {
            successors: HashMap::default(),
            notes: RefCell::new(vec![]),
        }
    }

    pub(super) fn evaluate<'a>(
        &mut self,
        store: &FormulaStore<'_, 'a>,
        graph: &Graph<'a>,
        atoms: &AtomValues<'a>,
    ) -> Result<(), RuntimeError> {
        self.successors.clear();
        for edge_id in 0..graph.edge_ids() {
            let edge = graph.edge(edge_id as u32);
            let Some(encoded) = &edge.concrete_successor else {
                continue;
            };
            if timed_out(graph) {
                return Err(engine_error(
                    store.explorer,
                    "native liveness checking timed out".into(),
                ));
            }
            let successor = encoded.decode_in(store.explorer);
            if successor == graph_state(store.explorer, graph, edge.target as usize)? {
                continue;
            }
            let mut values = vec![false; atoms.ids.len()];
            for (expression, atom) in &atoms.ids {
                let Value::Bool(value) = store.eval(expression, Some(&successor))? else {
                    return Err(RuntimeError {
                        stop: None,
                        message: "temporal atom did not evaluate to Boolean".into(),
                        source: store
                            .explorer
                            .model
                            .expression(expression.id)
                            .origin
                            .clone(),
                    });
                };
                values[*atom] = value;
            }
            self.successors.insert(edge_id as u32, values);
        }
        Ok(())
    }

    pub(super) fn successor(&self, edge: u32) -> Option<&[bool]> {
        self.successors.get(&edge).map(Vec::as_slice)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn keep<'a>(
        &self,
        explorer: &Explorer<'a>,
        graph: &Graph<'a>,
        steps: &StepValues<'a>,
        tableau: bool,
        source: (u32, u32),
        target: (u32, u32),
        edge: u32,
        kept: &mut HashMap<(u32, u32), u32>,
    ) -> bool {
        if tableau && target.0 <= source.0 && self.successors.contains_key(&edge) {
            self.note(format!(
                "{} reaches a tableau node of a state that TLC has already expanded through a state that is not the kept one; TLC then expands that state, native the kept one",
                action_name(explorer, graph, edge)
            ));
        }
        let Some(&first) = kept.get(&target) else {
            kept.insert(target, edge);
            return true;
        };
        let differs = !same_facts(graph, steps, first, edge);
        if target.0 < source.0 {
            if differs {
                self.dropped_note(explorer, graph, first, edge);
            }
            return false;
        }
        if target.0 == source.0 && target.1 != source.1 && differs {
            self.note(format!(
                "{} and {} reach one view value of the same state at another tableau node; which edge TLC keeps depends on the order in which it writes the tableau nodes",
                action_name(explorer, graph, first),
                action_name(explorer, graph, edge)
            ));
        }
        true
    }

    pub(super) fn keep_edge<'a>(
        &self,
        explorer: &Explorer<'a>,
        graph: &Graph<'a>,
        source: usize,
        edge: u32,
        kept: &mut HashMap<u32, u32>,
    ) -> bool {
        let target = graph.edge(edge).target;
        if target as usize >= source {
            return true;
        }
        let Some(&first) = kept.get(&target) else {
            kept.insert(target, edge);
            return true;
        };
        let (a, b) = (graph.edge(first), graph.edge(edge));
        if a.concrete_successor != b.concrete_successor
            || a.fairness_instances != b.fairness_instances
        {
            self.dropped_note(explorer, graph, first, edge);
        }
        false
    }

    fn dropped_note<'a>(&self, explorer: &Explorer<'a>, graph: &Graph<'a>, first: u32, edge: u32) {
        self.note(format!(
            "{} and {} reach one view value that TLC has already expanded, and their liveness facts differ; TLC keeps the edge that it meets first in its SetOfStates, which native takes to be generation order ({} first), but the order of that table can differ",
            action_name(explorer, graph, first),
            action_name(explorer, graph, edge),
            action_name(explorer, graph, first),
        ));
    }

    fn note(&self, text: String) {
        let mut notes = self.notes.borrow_mut();
        if !notes.contains(&text) {
            notes.push(text);
        }
    }

    pub(in crate::explore) fn into_notes(self) -> Vec<String> {
        self.notes.into_inner()
    }

    pub(in crate::explore) fn into_mark(self) -> Option<trace::ViewMark> {
        let notes = self.into_notes();
        (!notes.is_empty()).then(|| trace::ViewMark {
            name: String::new(),
            state: trace::ViewState::Unknown,
            applied: true,
            conditional: None,
            reason: None,
            witness: None,
            accepted: false,
            verdict_matched: false,
            tlc_rule: Some(notes.join("; ")),
        })
    }
}

fn action_name<'a>(explorer: &Explorer<'a>, graph: &Graph<'a>, edge: u32) -> String {
    graph.edge(edge).transition.map_or_else(
        || "a stutter step".into(),
        |label| {
            let label = &graph.labels[label as usize];
            explorer
                .checked
                .names
                .display(&explorer.model.symbol(label.action).source_name)
                .to_string()
        },
    )
}

fn same_facts<'a>(graph: &Graph<'a>, steps: &StepValues<'a>, first: u32, edge: u32) -> bool {
    let (a, b) = (graph.edge(first), graph.edge(edge));
    a.changes_state == b.changes_state
        && a.changed_variables == b.changed_variables
        && a.fairness_instances == b.fairness_instances
        && (0..steps.ids.len())
            .all(|atom| steps.values.get(first, &None, atom) == steps.values.get(edge, &None, atom))
}

pub(super) fn applies(graph: &Graph<'_>) -> bool {
    graph.edge_rows_readable()
        && (0..graph.edge_ids()).any(|edge| graph.edge(edge as u32).concrete_successor.is_some())
}
