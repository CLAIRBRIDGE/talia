use super::*;
use crate::budget::{Action, Path};

pub(in crate::explore) enum Omitted {
    Incomplete,
    TooLarge,
    Stopped,
}

const STOP_ROWS: usize = 4096;

fn test_stop(stage: &str, index: usize) {
    static AT: std::sync::OnceLock<Option<(String, usize)>> = std::sync::OnceLock::new();
    let at = AT.get_or_init(|| {
        let text = crate::test_hook!("STOP_IN_MERGE").ok()?;
        let (stage, index) = text.split_once(':')?;
        Some((stage.to_string(), index.parse().ok()?))
    });
    if at.as_ref().is_some_and(|(s, i)| s == stage && *i == index) {
        crate::trace::stop_for_memory(
            "the run stopped at its memory limit: resident memory 0 MB is over the limit of 0 MB (test seam)"
                .into(),
        );
    }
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
                "phase": "merge",
                "stage": name,
                "resident": crate::memory::read_resident_bytes().unwrap_or(0),
                "ms": crate::observe::ms(self.0.elapsed()),
            })
        });
    }

    fn parts(&self, parts: serde_json::Value) {
        crate::observe::engine_event("graph_parts", || parts);
    }
}

pub(in crate::explore) type RowMaps = BTreeMap<(String, String, bool), Vec<Option<usize>>>;

pub(in crate::explore) fn merge(
    graphs: &BTreeMap<(String, String, bool), Graph<'_>>,
    limit: Option<usize>,
) -> Result<(crate::budget::Graph, RowMaps), Omitted> {
    let mut row_maps = RowMaps::new();
    let stages = Stages::new();
    let mut graphs_of: BTreeMap<&String, usize> = BTreeMap::new();
    for (scenario, _, _) in graphs.keys() {
        *graphs_of.entry(scenario).or_default() += 1;
    }
    let mut output = crate::budget::Graph::default();
    let mut path_ids = BTreeMap::<Path, u32>::new();
    let mut values = Vec::<BTreeMap<trace::Value, u32>>::new();
    let mut action_ids = BTreeMap::<Action, usize>::new();
    let mut before = BTreeSet::<(u32, u32)>::new();
    let mut rows = Vec::<Vec<(u32, u32)>>::new();
    let mut scenario = None;
    let mut row_ids = HashMap::<Vec<(u32, u32)>, usize>::default();
    let mut edge_set = HashSet::<[usize; 3]>::default();
    let mut initial_set = HashSet::<usize>::default();
    for (key, graph) in graphs {
        let graph_scenario = &key.0;
        let capture = graph.capture.as_ref().ok_or(Omitted::Incomplete)?;
        stages.parts(capture.parts());
        if capture.over {
            return Err(Omitted::TooLarge);
        }
        if capture.ends.len() != stored_states(graph) {
            return Err(Omitted::Incomplete);
        }
        if output.variables.is_empty() {
            output.variables = capture
                .variables
                .iter()
                .map(|(name, _)| name.clone())
                .collect();
        }
        if scenario != Some(graph_scenario) {
            scenario = Some(graph_scenario);
            row_ids.clear();
        }
        let mut path_map = Vec::with_capacity(capture.paths.len());
        let mut value_maps = Vec::with_capacity(capture.paths.len());
        for (path, local) in capture.paths.iter().zip(&capture.values) {
            let next = path_ids.len() as u32;
            let id = *path_ids.entry(path.clone()).or_insert_with(|| {
                output.paths.push(path.clone());
                values.push(BTreeMap::new());
                next
            });
            path_map.push(id);
            let mut in_order = vec![None; local.len()];
            for (value, index) in local {
                in_order[*index as usize] = Some(value);
            }
            let global = &mut values[id as usize];
            value_maps.push(
                in_order
                    .into_iter()
                    .map(|value| {
                        let value = value.expect("value indexes are dense");
                        let next = global.len() as u32;
                        *global.entry(value.clone()).or_insert(next)
                    })
                    .collect::<Vec<_>>(),
            );
        }
        before.extend(
            capture
                .before
                .iter()
                .map(|(a, b)| (path_map[*a as usize], path_map[*b as usize])),
        );
        let single = graphs_of[graph_scenario] == 1;
        let mut row_of = Vec::with_capacity(capture.ends.len());
        let mut start = 0;
        for (state, end) in capture.ends.iter().enumerate() {
            test_stop("rows", state);
            if state % STOP_ROWS == STOP_ROWS - 1 && crate::trace::interrupted() {
                return Err(Omitted::Stopped);
            }
            let cells = &capture.cells[start..*end];
            start = *end;
            if !capture.kept[state] || graph.constraint_stopped.contains(&state) {
                row_of.push(None);
                continue;
            }
            let row: Vec<(u32, u32)> = cells
                .iter()
                .map(|(path, value)| {
                    (
                        path_map[*path as usize],
                        value_maps[*path as usize][*value as usize],
                    )
                })
                .collect();
            let next = rows.len();
            if single {
                rows.push(row);
                row_of.push(Some(next));
                continue;
            }
            let id = *row_ids.entry(row).or_insert_with_key(|row| {
                rows.push(row.clone());
                next
            });
            row_of.push(Some(id));
        }
        stages.at("rows_joined");
        for &row in &row_of[..graph.initial_count] {
            if let Some(id) = row
                && initial_set.insert(id)
            {
                output.initial.push(id);
            }
        }
        let actions: Vec<usize> = capture
            .actions
            .iter()
            .map(|action| {
                let next = action_ids.len();
                *action_ids.entry(action.clone()).or_insert_with(|| {
                    output.actions.push(action.clone());
                    next
                })
            })
            .collect();
        for (at, [from, to, action]) in capture.edges.iter().enumerate() {
            test_stop("edges", at);
            if at % STOP_ROWS == STOP_ROWS - 1 && crate::trace::interrupted() {
                return Err(Omitted::Stopped);
            }
            let (Some(from), Some(to)) = (row_of[*from as usize], row_of[*to as usize]) else {
                continue;
            };
            let edge = [from, to, actions[*action as usize]];
            if single || edge_set.insert(edge) {
                output.edges.push(edge);
            }
        }
        row_maps.insert(key.clone(), row_of);
    }
    stages.at("edges_joined");
    let mut order = path_order(output.paths.len(), &before);
    order.sort_by_key(|path| output.paths[*path].variable);
    let mut position = vec![0u32; order.len()];
    for (at, path) in order.iter().enumerate() {
        position[*path] = at as u32;
    }
    output.paths = order
        .iter()
        .map(|path| output.paths[*path].clone())
        .collect();
    output.values = order
        .iter()
        .map(|path| {
            let mut in_order = vec![None; values[*path].len()];
            for (value, index) in std::mem::take(&mut values[*path]) {
                in_order[index as usize] = Some(value);
            }
            in_order
                .into_iter()
                .map(|value| value.expect("value indexes are dense"))
                .collect()
        })
        .collect();
    output.states = Vec::with_capacity(rows.len());
    for (at, cells) in rows.into_iter().enumerate() {
        if at % STOP_ROWS == 0 && crate::trace::interrupted() {
            return Err(Omitted::Stopped);
        }
        let mut row = vec![None; order.len()];
        for (path, value) in cells {
            row[position[path as usize] as usize] = Some(value);
        }
        output.states.push(row);
    }
    stages.at("states_built");
    stages.parts(serde_json::json!({
        "merge_edges": output.edges.capacity() * std::mem::size_of::<[usize; 3]>(),
        "merge_edge_set": edge_set.capacity() * (std::mem::size_of::<[usize; 3]>() + 1),
        "merge_row_ids": row_ids.capacity() * (std::mem::size_of::<(Vec<(u32, u32)>, usize)>() + 1),
        "merge_states": output.states.len() * (std::mem::size_of::<Vec<Option<u32>>>() + order.len() * 8),
    }));
    if limit.is_some_and(|limit| output.json_bytes() > limit) {
        return Err(Omitted::TooLarge);
    }
    Ok((output, row_maps))
}

fn path_order(count: usize, before: &BTreeSet<(u32, u32)>) -> Vec<usize> {
    let mut waiting = vec![0usize; count];
    let mut after = vec![Vec::new(); count];
    for (a, b) in before {
        if a != b {
            waiting[*b as usize] += 1;
            after[*a as usize].push(*b as usize);
        }
    }
    let mut ready: BTreeSet<usize> = (0..count).filter(|path| waiting[*path] == 0).collect();
    let mut order = Vec::with_capacity(count);
    let mut placed = vec![false; count];
    while order.len() < count {
        let next = match ready.pop_first() {
            Some(next) => next,
            None => {
                debug_assert!(false, "graph path order has a cycle");
                (0..count)
                    .find(|path| !placed[*path])
                    .expect("an unplaced path")
            }
        };
        if placed[next] {
            continue;
        }
        placed[next] = true;
        order.push(next);
        for later in &after[next] {
            waiting[*later] = waiting[*later].saturating_sub(1);
            if waiting[*later] == 0 && !placed[*later] {
                ready.insert(*later);
            }
        }
    }
    order
}
