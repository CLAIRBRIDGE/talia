use super::budget_bound::{check, counter};
use serde_json::{Value, json};
use std::process::Command;

const FIXTURES: &str = "tests/fixtures/report-graph";

fn report_of(model: &str) -> Value {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            &format!("{FIXTURES}/{model}.tal"),
            "--graph",
            "--json",
            "--deterministic",
        ])
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert!(report.get("graph_omitted").is_none(), "{report}");
    report
}

fn graph_of(model: &str) -> Value {
    report_of(model)["graph"].clone()
}

fn old_graph_of(model: &str) -> Value {
    let text = std::fs::read_to_string(format!("{FIXTURES}/{model}.old.json")).unwrap();
    serde_json::from_str(&text).unwrap()
}

fn rebuild(graph: &Value, state: usize) -> Value {
    let variables = graph["variables"].as_array().unwrap();
    let mut built = vec![None; variables.len()];
    for (index, cell) in graph["states"][state]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
    {
        if cell.is_null() {
            continue;
        }
        let path = &graph["paths"][index];
        let leaf = graph["values"][index][cell.as_u64().unwrap() as usize].clone();
        let variable = path["variable"].as_u64().unwrap() as usize;
        put(
            &mut built[variable],
            path["steps"].as_array().unwrap(),
            leaf,
        );
    }
    let mut values = serde_json::Map::new();
    for (name, value) in variables.iter().zip(built) {
        values.insert(
            name.as_str().unwrap().into(),
            value.expect("a variable without a value"),
        );
    }
    Value::Object(values)
}

fn put(slot: &mut Option<Value>, steps: &[Value], leaf: Value) {
    let Some((step, rest)) = steps.split_first() else {
        assert!(slot.is_none(), "two leaves at one place");
        *slot = Some(leaf);
        return;
    };
    let (node, list, name, label) = if let Some(key) = step.get("key") {
        let node = slot.get_or_insert_with(|| json!({"map": []}));
        (node, "map", "key", key.clone())
    } else {
        let record = step["record"].clone();
        let node = slot.get_or_insert_with(|| json!({"record": record.clone(), "fields": []}));
        assert_eq!(node["record"], record, "two constructors at one place");
        (node, "fields", "field", step["field"].clone())
    };
    let entries = node[list].as_array_mut().unwrap();
    if entries.last().is_none_or(|entry| entry[name] != label) {
        let mut entry = serde_json::Map::new();
        entry.insert(name.into(), label);
        entry.insert("value".into(), Value::Null);
        entries.push(Value::Object(entry));
    }
    let entry = entries.last_mut().unwrap();
    let mut child = Some(entry["value"].take()).filter(|value| !value.is_null());
    put(&mut child, rest, leaf);
    entry["value"] = child.unwrap();
}

fn record_objects(value: &mut Value, declared: &[(&str, &[&str])]) {
    match value {
        Value::Object(object) if object.get("fields").is_some_and(Value::is_array) => {
            let fields = object["fields"].as_array().unwrap().clone();
            let names: Vec<&str> = fields
                .iter()
                .map(|f| f["field"].as_str().unwrap())
                .collect();
            let record = object["record"].as_str().unwrap();
            if let Some((_, order)) = declared.iter().find(|(name, _)| *name == record) {
                assert_eq!(&names, order, "fields of {record} out of order");
            }
            let mut out = serde_json::Map::new();
            for mut field in fields {
                record_objects(&mut field["value"], declared);
                out.insert(
                    field["field"].as_str().unwrap().into(),
                    field["value"].take(),
                );
            }
            object.insert("fields".into(), Value::Object(out));
        }
        Value::Object(object) => object
            .values_mut()
            .for_each(|item| record_objects(item, declared)),
        Value::Array(items) => items
            .iter_mut()
            .for_each(|item| record_objects(item, declared)),
        _ => {}
    }
}

fn rebuilds_every_old_state(model: &str, declared: &[(&str, &[&str])]) {
    let graph = graph_of(model);
    let old = old_graph_of(model);
    let old_states = old["states"].as_array().unwrap();
    assert_eq!(graph["states"].as_array().unwrap().len(), old_states.len());
    for (id, old_state) in old_states.iter().enumerate() {
        assert_eq!(old_state["id"], id);
        let mut state = rebuild(&graph, id);
        record_objects(&mut state, declared);
        assert_eq!(state, old_state["values"], "state {id} of {model}");
    }
    let old_initial: Vec<usize> = old_states
        .iter()
        .enumerate()
        .filter(|(_, state)| state["initial"] == true)
        .map(|(id, _)| id)
        .collect();
    assert_eq!(graph["initial"], json!(old_initial));
    let edges: Vec<Value> = graph["edges"]
        .as_array()
        .unwrap()
        .chunks(3)
        .map(|edge| {
            let action = &graph["actions"][edge[2].as_u64().unwrap() as usize];
            json!({"from": edge[0], "to": edge[1], "action": action["action"], "line": action["line"]})
        })
        .collect();
    assert_eq!(Value::Array(edges), old["edges"]);
}

#[test]
fn report_graph_rebuilds_every_state_of_a_map_model() {
    rebuilds_every_old_state("tickets", &[]);
}

#[test]
fn report_graph_rebuilds_every_state_of_a_record_model() {
    rebuilds_every_old_state(
        "records",
        &[
            ("Prepare", &["ballot"]),
            ("Promise", &["ballot", "accepted"]),
        ],
    );
}

fn path(graph: &Value, name: &str, steps: Value) -> usize {
    let variable = graph["variables"]
        .as_array()
        .unwrap()
        .iter()
        .position(|v| v == name)
        .unwrap();
    graph["paths"]
        .as_array()
        .unwrap()
        .iter()
        .position(|p| p["variable"] == variable && p["steps"] == steps)
        .unwrap_or_else(|| panic!("no path {name} {steps} in {graph}"))
}

fn cells(graph: &Value, path: usize) -> Vec<Value> {
    graph["states"]
        .as_array()
        .unwrap()
        .iter()
        .map(|state| state[path].clone())
        .collect()
}

#[test]
fn report_graph_cell_is_null_where_a_state_has_no_such_key() {
    let graph = graph_of("records");
    let ack = path(&graph, "notes", json!([{"key": "ack"}, {"key": "ballot"}]));
    let cells = cells(&graph, ack);
    assert!(cells.iter().any(Value::is_null), "{graph}");
    assert!(cells.iter().any(|cell| cell.is_u64()), "{graph}");
    assert_eq!(graph["values"][ack], json!([true]));
}

#[test]
fn report_graph_keeps_an_empty_map_as_a_leaf() {
    let graph = graph_of("records");
    let whole = path(&graph, "notes", json!([]));
    assert_eq!(graph["values"][whole], json!([{"map": []}]));
    assert_eq!(cells(&graph, whole)[0], 0);
    assert!(cells(&graph, whole).iter().any(Value::is_null));
    let inner = path(&graph, "notes", json!([{"key": "ballot"}]));
    assert_eq!(graph["values"][inner], json!([{"map": []}]));
}

#[test]
fn report_graph_steps_tell_a_map_key_from_a_record_field() {
    let graph = graph_of("records");
    let field = path(
        &graph,
        "last",
        json!([{"record": "Promise", "field": "ballot"}]),
    );
    let key = path(&graph, "notes", json!([{"key": "ballot"}]));
    assert_ne!(field, key);
    let ack = path(&graph, "last", json!([]));
    assert_eq!(
        graph["values"][ack],
        json!([{"record": "Ack", "fields": {}}])
    );
    assert!(cells(&graph, field).iter().any(Value::is_null));
}

#[test]
fn report_graph_above_the_byte_limit_is_left_out() {
    let states = u32::try_from(talia::budget::GRAPH_JSON_LIMIT / 20).unwrap();
    let report = check(&counter(states), states + 10, 600_000, 1);
    assert!(report.get("graph").is_none());
    assert_eq!(
        report["graph_omitted"], "too_many_states",
        "{}",
        report["jobs"]
    );
    for job in report["jobs"].as_array().unwrap() {
        assert_eq!(job["states"], states + 1);
        assert!(job["incomplete"].is_null());
    }
}

#[test]
fn report_graph_joins_the_graphs_of_several_scenarios() {
    let text = counter(3) + "\nscenario alpha {}\nscenario beta {}";
    let report = check(&text, 100, 10000, 1);
    let graph = &report["graph"];
    let initial: Vec<u64> = graph["initial"]
        .as_array()
        .unwrap()
        .iter()
        .map(|id| id.as_u64().unwrap())
        .collect();
    assert!(initial.len() > 1, "{report}");
    assert_eq!(
        initial,
        (0..initial.len() as u64).map(|g| 4 * g).collect::<Vec<_>>()
    );
    assert_eq!(graph["states"].as_array().unwrap().len(), 4 * initial.len());
    assert_eq!(graph["values"], json!([[0, 1, 2, 3]]));
    let edges = graph["edges"].as_array().unwrap();
    assert_eq!(edges.len(), 3 * 3 * initial.len());
    for edge in edges.chunks(3) {
        let (from, to) = (edge[0].as_u64().unwrap(), edge[1].as_u64().unwrap());
        assert_eq!((to, from / 4), (from + 1, to / 4), "{report}");
    }
    for (id, state) in graph["states"].as_array().unwrap().iter().enumerate() {
        assert_eq!(state, &json!([id % 4]));
    }
}

fn edge_list(graph: &Value) -> Vec<(u64, u64, String)> {
    graph["edges"]
        .as_array()
        .unwrap()
        .chunks(3)
        .map(|edge| {
            let action = &graph["actions"][edge[2].as_u64().unwrap() as usize];
            (
                edge[0].as_u64().unwrap(),
                edge[1].as_u64().unwrap(),
                action["action"].as_str().unwrap().to_owned(),
            )
        })
        .collect()
}

#[test]
fn report_graph_holds_the_states_that_the_report_counts() {
    let report = report_of("stopped");
    let graph = &report["graph"];
    let jobs = report["jobs"].as_array().unwrap();
    assert!(!jobs.is_empty());
    for job in jobs {
        assert_eq!(job["states"], 4, "{}", report["jobs"]);
        assert_eq!(
            graph["states"].as_array().unwrap().len() as u64,
            job["states"].as_u64().unwrap(),
            "{graph}"
        );
    }
    assert_eq!(graph["initial"], json!([0]), "{graph}");
    let x = path(graph, "x", json!([]));
    let flag = path(graph, "flag", json!([]));
    let mut seen: Vec<(Value, Value)> = graph["states"]
        .as_array()
        .unwrap()
        .iter()
        .map(|state| {
            (
                graph["values"][x][state[x].as_u64().unwrap() as usize].clone(),
                graph["values"][flag][state[flag].as_u64().unwrap() as usize].clone(),
            )
        })
        .collect();
    seen.sort_by_key(|(x, _)| x.as_u64());
    assert_eq!(
        seen,
        (0..4).map(|x| (json!(x), json!(false))).collect::<Vec<_>>()
    );
}

#[test]
fn report_graph_holds_each_state_once() {
    let graph = graph_of("stopped");
    let states = graph["states"].as_array().unwrap();
    for (a, first) in states.iter().enumerate() {
        for (b, second) in states.iter().enumerate().skip(a + 1) {
            assert_ne!(first, second, "states {a} and {b} are equal in {graph}");
        }
    }
}

#[test]
fn report_graph_reaches_every_state_by_allowed_steps() {
    let graph = graph_of("stopped");
    let edges: Vec<_> = edge_list(&graph)
        .into_iter()
        .filter(|(_, _, action)| action != "jump" && action != "flip")
        .collect();
    let mut reached: Vec<u64> = graph["initial"]
        .as_array()
        .unwrap()
        .iter()
        .map(|id| id.as_u64().unwrap())
        .collect();
    let mut next = 0;
    while next < reached.len() {
        let from = reached[next];
        next += 1;
        for (_, to, _) in edges.iter().filter(|(source, _, _)| *source == from) {
            if !reached.contains(to) {
                reached.push(*to);
            }
        }
    }
    reached.sort();
    let all: Vec<u64> = (0..graph["states"].as_array().unwrap().len() as u64).collect();
    assert_eq!(reached, all, "{graph}");
}

#[test]
fn report_graph_has_no_repeated_edges() {
    let graph = graph_of("stopped");
    let edges = edge_list(&graph);
    let mut distinct = edges.clone();
    distinct.sort();
    distinct.dedup();
    assert_eq!(distinct.len(), edges.len(), "{graph}");
    assert_eq!(edges.len(), 4, "{graph}");
    assert_eq!(
        edges
            .iter()
            .filter(|(_, _, action)| action == "wrap")
            .count(),
        1
    );
}

#[test]
fn report_graph_joins_the_searches_of_one_scenario_by_value() {
    let text = counter(3).replace("spec main { allow Deadlock }\n", "")
        + "scenario shared {}\nspec main {\n allow Deadlock\n run shared\n}\n"
        + "spec other {\n allow Deadlock\n run shared\n}\n";
    let report = check(&text, 100, 10000, 1);
    let graph = &report["graph"];
    let jobs = report["jobs"].as_array().unwrap();
    assert!(jobs.iter().any(|job| job["spec"] == "other"), "{report}");
    for job in jobs {
        assert_eq!(job["scenario"], "shared");
        assert_eq!(job["states"], 4);
    }
    assert_eq!(graph["initial"], json!([0]), "{report}");
    for (id, state) in graph["states"].as_array().unwrap().iter().enumerate() {
        assert_eq!(state, &json!([id]), "{report}");
    }
    assert_eq!(graph["states"].as_array().unwrap().len(), 4);
    assert_eq!(
        graph["edges"],
        json!([0, 1, 0, 1, 2, 0, 2, 3, 0]),
        "{report}"
    );
}
