use super::*;
use crate::budget::{Action, Graph, Path, Step};
use crate::trace::Value;
use serde_json::json;

pub(super) fn folder(test: &str) -> std::path::PathBuf {
    std::env::temp_dir().join(format!("talia-graph-file-{}-{test}", std::process::id()))
}

pub(super) fn int(value: i64) -> Value {
    Value::Int(value.to_string())
}

pub(super) fn sample() -> Graph {
    let key = |name: &str| Step::Key {
        key: Value::Atom(name.into()),
    };
    Graph {
        variables: vec!["m".into(), "r".into()],
        paths: vec![
            Path {
                variable: 0,
                steps: vec![key("a")],
            },
            Path {
                variable: 0,
                steps: vec![key("b")],
            },
            Path {
                variable: 1,
                steps: vec![Step::Field {
                    record: "Point".into(),
                    field: "x".into(),
                }],
            },
        ],
        values: vec![
            vec![int(0), int(1)],
            vec![Value::Bool(true)],
            vec![Value::Set(vec![int(1), int(2)]), Value::String("s".into())],
        ],
        states: vec![
            vec![Some(0), None, Some(0)],
            vec![Some(1), Some(0), Some(1)],
            vec![Some(0), None, None],
            vec![Some(1), Some(0), Some(0)],
        ],
        initial: vec![0, 2],
        actions: vec![
            Action {
                action: "step".into(),
                line: 3,
            },
            Action {
                action: "reset".into(),
                line: 7,
            },
            Action {
                action: "other".into(),
                line: 9,
            },
        ],
        edges: vec![[0, 1, 0], [1, 3, 2], [3, 0, 1], [2, 2, 0], [0, 3, 1]],
        traces: Vec::new(),
    }
}

fn graph_json(file: &GraphFile) -> serde_json::Value {
    let meta: serde_json::Value = serde_json::from_str(&file.meta).unwrap();
    let edges: Vec<u32> = file.edges.iter().flatten().copied().collect();
    json!({
        "variables": meta["variables"],
        "paths": meta["paths"],
        "values": meta["values"],
        "states": file.states,
        "initial": meta["initial"],
        "actions": meta["actions"],
        "edges": edges,
    })
}

pub(super) fn round_trip(test: &str, graph: &Graph) -> GraphFile {
    let dir = folder(test);
    write(&dir, graph, &[], "r").unwrap();
    for name in [STATES_FILE, STEPS_FILE, META_FILE] {
        assert!(dir.join(name).is_file(), "{name}");
    }
    let file = read(&dir).unwrap();
    fs::remove_dir_all(&dir).unwrap();
    file
}

#[test]
fn a_graph_folder_gives_back_every_member_of_the_graph() {
    let graph = sample();
    let file = round_trip("sample", &graph);
    assert_eq!(file.states, graph.states);
    let edges: Vec<[usize; 3]> = file
        .edges
        .iter()
        .map(|edge| edge.map(|id| id as usize))
        .collect();
    assert_eq!(edges, graph.edges);
    assert_eq!(graph_json(&file), serde_json::to_value(&graph).unwrap());
    let meta: serde_json::Value = serde_json::from_str(&file.meta).unwrap();
    assert_eq!(meta["schema"], SCHEMA);
    assert_eq!(
        (meta["states"].clone(), meta["steps"].clone()),
        (json!(4), json!(5))
    );
}

#[test]
fn a_graph_with_no_paths_or_edges_has_its_states() {
    let graph = Graph {
        states: vec![Vec::new(); 3],
        initial: vec![0],
        ..Graph::default()
    };
    let file = round_trip("empty", &graph);
    assert_eq!(file.states, graph.states);
    assert!(file.edges.is_empty());
    let file = round_trip("nothing", &Graph::default());
    assert!(file.states.is_empty() && file.edges.is_empty());
}

#[test]
fn a_table_longer_than_a_row_group_reads_back_whole() {
    let rows = ROW_GROUP + 3;
    let graph = Graph {
        variables: vec!["x".into()],
        paths: vec![Path {
            variable: 0,
            steps: Vec::new(),
        }],
        values: vec![vec![int(0), int(1), int(2)]],
        states: (0..rows)
            .map(|row| vec![(row % 4 != 3).then_some((row % 4) as u32)])
            .collect(),
        initial: vec![0],
        actions: vec![Action {
            action: "next".into(),
            line: 1,
        }],
        edges: (0..rows).map(|row| [row, (row + 1) % rows, 0]).collect(),
        traces: Vec::new(),
    };
    let file = round_trip("long", &graph);
    assert_eq!(file.states, graph.states);
    assert_eq!(file.edges.len(), rows);
    assert!(
        file.edges
            .iter()
            .zip(&graph.edges)
            .all(|(read, written)| read.map(|id| id as usize) == *written)
    );
}

#[test]
fn a_folder_of_another_schema_is_refused() {
    let dir = folder("schema");
    write(&dir, &sample(), &[], "r").unwrap();
    let meta = fs::read_to_string(dir.join(META_FILE)).unwrap();
    fs::write(dir.join(META_FILE), meta.replace(SCHEMA, "talia-graph-v0")).unwrap();
    let error = read(&dir).err().unwrap();
    assert!(error.contains("talia-graph-v0"), "{error}");
    fs::write(
        dir.join(META_FILE),
        meta.replace(r#""states":4"#, r#""states":5"#),
    )
    .unwrap();
    let error = read(&dir).err().unwrap();
    assert!(error.contains("4 rows, not 5"), "{error}");
    fs::remove_dir_all(&dir).unwrap();
}
