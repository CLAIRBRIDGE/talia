// A pipeline can have many starting states. Keep one row per path when the full
// graph is too large for the page. No second search, and no graph in the cache.
use super::*;
use crate::budget::{GRAPH_JSON_LIMIT, Graph};
use serde_json::value::RawValue;
use std::collections::HashSet;

// Only a page requesting decisions gets this extra temporary capture space.
// Both the ordinary graph and the projected table keep the usual wire limit.
pub(super) const CAPTURE_LIMIT: usize = 2 * GRAPH_JSON_LIMIT;
pub(super) type Flow = Arc<RawValue>;

#[derive(Serialize)]
struct Table<'a> {
    actions: Vec<&'a str>,
    columns: Vec<&'a str>,
    values: &'a [Vec<trace::Value>],
    rows: Vec<&'a [Option<u32>]>,
}

// For a single-writer variable the terminal value is the value after its
// writer ran. The page uses the source model to exclude multi-writer columns.
fn project(graph: &Graph) -> Option<Table<'_>> {
    if graph.initial.is_empty()
        || graph.edges.is_empty()
        || graph.paths.is_empty()
        || graph.values.len() != graph.paths.len()
        || graph.paths.iter().any(|p| !p.steps.is_empty())
    {
        return None;
    }
    let columns = graph
        .paths
        .iter()
        .map(|p| graph.variables.get(p.variable).map(String::as_str))
        .collect::<Option<Vec<_>>>()?;
    let mut next = vec![None; graph.states.len()];
    for &[from, to, action] in &graph.edges {
        let slot = next.get_mut(from)?;
        if slot.is_some() {
            return None;
        }
        *slot = Some((to, graph.actions.get(action)?.action.as_str()));
    }
    let mut visited = vec![false; graph.states.len()];
    let mut actions = Vec::new();
    let mut rows = Vec::with_capacity(graph.initial.len());
    for &start in &graph.initial {
        let mut at = start;
        let mut depth = 0;
        loop {
            // Distinct inputs are immutable, so two paths must never merge.
            if std::mem::replace(visited.get_mut(at)?, true) {
                return None;
            }
            let Some((to, action)) = next[at] else { break };
            if rows.is_empty() {
                actions.push(action);
            }
            if actions.get(depth) != Some(&action) {
                return None;
            }
            depth += 1;
            at = to;
        }
        let row = &graph.states[at];
        if depth != actions.len()
            || row.len() != columns.len()
            || row
                .iter()
                .zip(&graph.values)
                .any(|(cell, domain)| cell.is_none_or(|v| v as usize >= domain.len()))
        {
            return None;
        }
        rows.push(row.as_slice());
    }
    if actions.len() < 2
        || actions.iter().collect::<HashSet<_>>().len() != actions.len()
        || visited.contains(&false)
    {
        return None;
    }
    Some(Table {
        actions,
        columns,
        values: &graph.values,
        rows,
    })
}

pub(super) fn compact(checked: &check::Checked, report: &mut trace::Report) -> Option<Flow> {
    if report.graph.as_ref()?.json_bytes() <= GRAPH_JSON_LIMIT {
        return None;
    }
    // Drop oversized graphs even if eligibility or projection fails.
    let graph = report.graph.take()?;
    report.graph_omitted = Some("too_many_states".into());
    let mut selected = report
        .jobs
        .iter()
        .filter(|job| job.reason.as_deref() != Some("not selected"))
        .peekable();
    let first = *selected.peek()?;
    if report.stopped.is_some()
        || selected.any(|job| {
            job.scenario != first.scenario
                || job.spec != first.spec
                || job.incomplete.is_some()
                || matches!(
                    job.actual,
                    trace::Actual::Timeout | trace::Actual::ToolError
                )
        })
        || graph_route::reduction(checked, report).is_some()
    {
        return None;
    }
    let table = project(&graph)?;
    let data = raw(&table);
    (data.get().len() <= GRAPH_JSON_LIMIT).then(|| Arc::from(data))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::{Action, Path};

    fn paths() -> Graph {
        Graph {
            variables: vec!["accepted".into()],
            paths: vec![Path {
                variable: 0,
                steps: vec![],
            }],
            values: vec![vec![trace::Value::Bool(false), trace::Value::Bool(true)]],
            actions: ["start", "finish"]
                .into_iter()
                .map(|action| Action {
                    action: action.into(),
                    line: 1,
                })
                .collect(),
            initial: vec![3, 0],
            states: [0, 0, 0, 0, 0, 1]
                .into_iter()
                .map(|i| vec![Some(i)])
                .collect(),
            edges: vec![[0, 1, 0], [3, 4, 0], [1, 2, 1], [4, 5, 1]],
            ..Default::default()
        }
    }

    #[test]
    fn outcomes_follow_initial_order_even_when_edges_interleave() {
        let graph = paths();
        let data = serde_json::to_value(project(&graph).unwrap()).unwrap();
        assert_eq!(
            data,
            serde_json::json!({
                "actions":["start","finish"],"columns":["accepted"],"values":[[false,true]],"rows":[[1],[0]]
            })
        );
    }

    #[test]
    fn only_disjoint_complete_paths_with_the_same_actions_are_eligible() {
        for edge in [[0, 2, 0], [2, 0, 0], [5, 2, 0], [8, 0, 0]] {
            let mut graph = paths();
            graph.edges.push(edge);
            assert!(project(&graph).is_none());
        }
        for edge in [[4, 2, 1], [4, 5, 0], [4, 9, 1], [4, 5, 9]] {
            let mut graph = paths();
            graph.edges[3] = edge;
            assert!(project(&graph).is_none());
        }
        let mut graph = paths();
        graph.edges.pop();
        assert!(project(&graph).is_none());
        let mut graph = paths();
        graph.actions[1].action = "start".into();
        assert!(project(&graph).is_none());
        let mut graph = paths();
        graph.states.push(vec![Some(1)]);
        assert!(project(&graph).is_none());
        for cell in [None, Some(2)] {
            let mut graph = paths();
            graph.states[2][0] = cell;
            assert!(project(&graph).is_none());
        }
    }

    #[test]
    fn oversized_graph_is_replaced_by_a_revision_bound_table() {
        let cache = RevisionCache::new(vec![PathBuf::from(
            "tests/fixtures/refinement-view/toggle.tal",
        )]);
        let snapshot = cache.snapshot();
        let (checked, compilation) = snapshot.compiled().unwrap();
        let mut report = explore::check_with_options(
            &compilation.source,
            checked,
            &compilation.artifacts.jobs,
            &explore::Options::default(),
            true,
        );
        let mut graph = paths();
        // Wide states with 14 immutable input bits and a three-phase control.
        graph.variables = (0..32).map(|i| format!("x{i}")).collect();
        graph.paths = (0..32)
            .map(|variable| Path {
                variable,
                steps: vec![],
            })
            .collect();
        graph.values.resize(32, graph.values[0].clone());
        graph.values[31] = (0..3).map(|i| trace::Value::Int(i.to_string())).collect();
        graph.initial.clear();
        graph.states.clear();
        graph.edges.clear();
        for input in 0..16384u32 {
            let start = graph.states.len();
            graph.initial.push(start);
            for phase in 0..3 {
                let mut state: Vec<_> = (0..31).map(|i| Some(input >> i & 1)).collect();
                state.push(Some(phase));
                graph.states.push(state);
            }
            graph
                .edges
                .extend([[start, start + 1, 0], [start + 1, start + 2, 1]]);
        }
        assert!(graph.json_bytes() <= CAPTURE_LIMIT);
        report.graph = Some(graph);
        let table = compact(checked, &mut report).unwrap();
        assert!(report.graph.is_none());
        assert_eq!(report.graph_omitted.as_deref(), Some("too_many_states"));
        assert!(table.get().len() < GRAPH_JSON_LIMIT);
        let kept = KeptResults::default();
        let key = checking::CheckKey {
            graph: true,
            decision_flow: true,
            ..Default::default()
        };
        kept.keep_result(
            snapshot.revision,
            &Default::default(),
            key,
            &report,
            Some(table.clone()),
        )
        .unwrap();
        let (_, _, cached) = kept.newest(snapshot.revision).unwrap();
        assert!(Arc::ptr_eq(&table, &cached.decision_flow.unwrap()));
        assert!(kept.newest(snapshot.revision + 1).is_none());
    }
}
