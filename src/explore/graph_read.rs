use super::*;

pub(super) fn transition_order<'a>(
    left: &Transition<'a>,
    right: &Transition<'a>,
    names: &[&str],
) -> CmpOrdering {
    names[left.action.0]
        .cmp(names[right.action.0])
        .then_with(|| {
            left.arguments
                .iter()
                .map(|(id, value)| (names[id.0], value))
                .cmp(
                    right
                        .arguments
                        .iter()
                        .map(|(id, value)| (names[id.0], value)),
                )
        })
        .then_with(|| left.source.file.cmp(&right.source.file))
        .then_with(|| left.source.line.cmp(&right.source.line))
        .then_with(|| left.source.column.cmp(&right.source.column))
}

pub(super) fn check_rank(graph: &Graph<'_>, state: usize) -> usize {
    if state < graph.initial_count {
        0
    } else {
        graph
            .parents
            .get(state)
            .ok()
            .flatten()
            .flatten()
            .map_or(usize::MAX, |parent| parent.state() + 1)
    }
}

impl Parent {
    pub(super) fn new(state: usize, label: u32) -> Self {
        let state = u32::try_from(state + 1)
            .ok()
            .and_then(std::num::NonZeroU32::new);
        Self {
            state: state.expect("native state count exceeds u32"),
            label,
        }
    }

    pub(super) fn state(self) -> usize {
        self.state.get() as usize - 1
    }
}

pub(super) fn graph_state<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    state_id: usize,
) -> Result<State<'a>, RuntimeError> {
    if !graph.fingerprint_only {
        return graph
            .states
            .get(state_id)
            .map(|state| state.decode_in(explorer))
            .map_err(|message| engine_error(explorer, message));
    }
    let mut chain = Vec::new();
    let mut current = state_id;
    while let Some(parent) = graph
        .parents
        .get(current)
        .map_err(|error| engine_error(explorer, error))?
        .flatten()
    {
        chain.push((current, parent));
        current = parent.state();
    }
    chain.reverse();
    let mut initial = explorer
        .initial_states(&graph.scenario)?
        .into_iter()
        .map(|state| (EncodedState::encode(&state), state))
        .collect::<Vec<_>>();
    initial.sort_by(|left, right| left.0.cmp(&right.0));
    initial.dedup_by(|left, right| left.0 == right.0);
    let (_, mut state) = initial
        .into_iter()
        .find(|(encoded, _)| graph.matches_state_row(current, encoded))
        .ok_or_else(|| {
            engine_error(
                explorer,
                format!("cannot reconstruct fingerprint state {current} from init"),
            )
        })?;
    for (target, parent) in chain {
        state = replay_successor(explorer, graph, &state, target, parent)?;
    }

    Ok(state)
}

pub(super) fn allows_deadlock(checked: &Checked, spec: &str) -> bool {
    checked.declarations.iter().any(|declaration| {
        declaration.name == spec
            && declaration
                .allowances
                .iter()
                .any(|allowance| allowance.value == "Deadlock")
    })
}

pub(super) fn graph_transition_sites<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
) -> Vec<TransitionSite> {
    let mut sites: BTreeMap<(Span, TransitionSiteKind, String), usize> = BTreeMap::new();
    for (id, count) in graph
        .transitions_by_site
        .chooses
        .iter()
        .copied()
        .enumerate()
    {
        if count == 0 {
            continue;
        }
        let action = &explorer.model.actions[id];
        let name = match &action.kind {
            ActionKind::Bound { binder, .. } => explorer.model.symbol(*binder).source_name.clone(),
            ActionKind::Choice(_) => "alternatives".into(),
            _ => unreachable!("only choose actions are transition attribution sites"),
        };
        *sites
            .entry((action.origin.clone(), TransitionSiteKind::Choose, name))
            .or_default() += count;
    }
    for (id, count) in graph
        .transitions_by_site
        .actions
        .iter()
        .copied()
        .enumerate()
    {
        if count == 0 {
            continue;
        }
        let symbol = &explorer.model.symbols[id];
        *sites
            .entry((
                symbol.origin.clone(),
                TransitionSiteKind::Action,
                symbol.source_name.clone(),
            ))
            .or_default() += count;
    }
    let total: usize = sites.values().sum();
    let mut sites = sites
        .into_iter()
        .map(|((location, kind, name), count)| {
            let hundredths = ((count as u128) * 10_000 + (total as u128 / 2)) / total as u128;
            TransitionSite {
                location,
                kind,
                name,
                count,
                percent: hundredths as f64 / 100.0,
            }
        })
        .collect::<Vec<_>>();
    sites.sort_by(|left, right| {
        right
            .count
            .cmp(&left.count)
            .then_with(|| left.location.cmp(&right.location))
            .then_with(|| left.kind.cmp(&right.kind))
            .then_with(|| left.name.cmp(&right.name))
    });
    sites
}

pub(super) fn replay_successor<'a>(
    explorer: &Explorer<'a>,
    graph: &Graph<'a>,
    before: &State<'a>,
    target: usize,
    parent: Parent,
) -> Result<State<'a>, RuntimeError> {
    #[cfg(test)]
    REPLAY_STEPS.with(|count| count.set(count.get() + 1));
    let label = &graph.labels[parent.label as usize];
    let index = graph
        .states
        .trace_index(target)
        .map_err(|error| engine_error(explorer, error))?;
    if let Some(index) = index {
        return explorer
            .successors(&graph.scenario, before)?
            .into_iter()
            .nth(index as usize)
            .filter(|transition| {
                transition.label() == *label
                    && graph.matches_state_row(target, &EncodedState::encode(&transition.successor))
            })
            .map(|transition| transition.successor)
            .ok_or_else(|| {
                engine_error(
                    explorer,
                    format!(
                        "cannot reconstruct fingerprint state {target} from parent {} by its \
                         transition {index}",
                        parent.state()
                    ),
                )
            });
    }
    let mut successors = explorer
        .successors(&graph.scenario, before)?
        .into_iter()
        .map(|transition| {
            #[cfg(test)]
            REPLAY_ENCODINGS.with(|count| count.set(count.get() + 1));
            (EncodedState::encode(&transition.successor), transition)
        })
        .collect::<Vec<_>>();
    successors.sort_by(|left, right| {
        left.0
            .cmp(&right.0)
            .then_with(|| transition_order(&left.1, &right.1, &explorer.symbol_names))
    });
    successors
        .into_iter()
        .find(|(encoded, transition)| {
            transition.label() == *label && graph.matches_state_row(target, encoded)
        })
        .map(|(_, transition)| transition.successor)
        .ok_or_else(|| {
            engine_error(
                explorer,
                format!(
                    "cannot reconstruct fingerprint state {target} from parent {}",
                    parent.state()
                ),
            )
        })
}

impl Graph<'_> {
    fn matches_state_row(&self, id: usize, state: &EncodedState) -> bool {
        self.states
            .matches_fingerprint_row(id, &self.longest_key.row(state))
    }
}

#[cfg(test)]
thread_local! {
    pub(super) static REPLAY_STEPS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(super) static REPLAY_ENCODINGS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}
