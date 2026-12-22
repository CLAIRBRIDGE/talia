use super::value::{js_number, number_text};
use super::*;
use serde::Serialize;
use serde_json::{Value, value::RawValue};

const CASES: &str = include_str!("../../serve-ui/src/fixtures/grid-cases.json");

#[derive(Deserialize)]
struct Case {
    name: String,
    graph: Box<RawValue>,
    candidates: Vec<String>,
    ranked: Value,
    auto: Value,
    grids: Vec<GridCase>,
}

#[derive(Deserialize)]
struct GridCase {
    x: String,
    y: String,
    grid: Value,
}

fn json(value: &impl Serialize) -> Value {
    serde_json::to_value(value).unwrap()
}

#[test]
fn each_shared_case_gives_the_grid_of_the_page() {
    let cases: Vec<Case> = serde_json::from_str(CASES).unwrap();
    assert!(cases.len() > 10);
    for case in &cases {
        let data = GridData::from_json(case.graph.get()).unwrap();
        let name = &case.name;
        assert_eq!(data.candidates(), case.candidates, "{name}: candidates");
        assert_eq!(json(&data.rank_axes()), case.ranked, "{name}: ranked");
        assert_eq!(json(&data.auto_axes()), case.auto, "{name}: auto");
        for grid in &case.grids {
            let (x, y) = (&grid.x, &grid.y);
            assert_eq!(
                json(&data.build_grid(x, y)),
                grid.grid,
                "{name}: grid {x} {y}"
            );
        }
    }
}

#[derive(Deserialize, Serialize)]
struct Members {
    variables: Box<RawValue>,
    paths: Box<RawValue>,
    values: Box<RawValue>,
    initial: Box<RawValue>,
}

#[derive(Deserialize)]
struct Tables {
    variables: Vec<String>,
    paths: Vec<TablePath>,
    values: Vec<Vec<Box<RawValue>>>,
    states: Vec<Vec<Option<u32>>>,
    actions: Vec<TableAction>,
    edges: Vec<usize>,
}

#[derive(Deserialize)]
struct TablePath {
    variable: usize,
}

#[derive(Deserialize)]
struct TableAction {
    action: String,
    line: usize,
}

pub(in crate::serve) fn write_folder(graph: &str, dir: &std::path::Path) {
    use crate::budget::Action;
    use crate::graph_file::{Cells, Column};
    let members: Members = serde_json::from_str(graph).unwrap();
    let tables: Tables = serde_json::from_str(graph).unwrap();
    let mut actions: Vec<Action> = tables
        .actions
        .into_iter()
        .map(|action| Action {
            action: action.action,
            line: action.line,
        })
        .collect();
    let listed = actions.len();
    let edges: Vec<[usize; 3]> = tables
        .edges
        .as_chunks::<3>()
        .0
        .iter()
        .map(|edge| [edge[0], edge[1], edge[2].min(listed)])
        .collect();
    if edges.iter().any(|edge| edge[2] == listed) {
        actions.push(Action {
            action: String::new(),
            line: 0,
        });
    }
    let columns: Vec<Column> = tables
        .paths
        .iter()
        .zip(&tables.values)
        .map(|(path, values)| Column {
            name: tables.variables[path.variable].clone(),
            cells: Cells::Json(values.iter().map(|value| value.get().to_owned()).collect()),
        })
        .collect();
    crate::graph_file::write_parts(dir, &columns, &tables.states, &edges, &actions, &members)
        .unwrap();
}

#[test]
fn a_graph_folder_names_a_column_as_the_grid_names_its_path() {
    use crate::budget::{Graph as Captured, Path, Step};
    use crate::trace::Value;
    let int = |text: &str| Value::Int(text.into());
    let keys = vec![
        int("12"),
        int("-4"),
        int("12345678901234567890"),
        int(&format!("1{}", "0".repeat(22))),
        Value::String("a b".into()),
        Value::Atom("Idle".into()),
        Value::Bool(false),
        Value::Tuple(vec![int("1"), Value::String("x".into())]),
        Value::Record("P".into(), vec![("x".into(), int("1"))]),
        Value::Record("None".into(), Vec::new()),
        Value::Set(vec![int("1"), int("2")]),
        Value::Map(Vec::new()),
        Value::Map(vec![(int("1"), Value::Bool(true))]),
        Value::Sequence(vec![int("1")]),
        Value::List(Vec::new()),
    ];
    let mut paths: Vec<Path> = keys
        .into_iter()
        .map(|key| Path {
            variable: 0,
            steps: vec![Step::Key { key }],
        })
        .collect();
    paths.push(Path {
        variable: 1,
        steps: vec![Step::Field {
            record: "R".into(),
            field: "f".into(),
        }],
    });
    let graph = Captured {
        variables: vec!["m".into(), "r".into()],
        values: vec![vec![Value::Bool(true)]; paths.len()],
        states: vec![vec![Some(0); paths.len()]],
        paths,
        initial: vec![0],
        ..Captured::default()
    };
    let data = GridData::from_json(&serde_json::to_string(&graph).unwrap()).unwrap();
    let names = crate::graph_file::column_names(&graph);
    let (keys, record) = names.split_at(names.len() - 1);
    assert_eq!(data.names[..keys.len()], *keys);
    assert_eq!(data.names[keys.len()..], ["r"]);
    assert_eq!(record, ["r.f"]);
}

#[test]
fn a_graph_folder_gives_the_grid_of_its_json() {
    let cases: Vec<Case> = serde_json::from_str(CASES).unwrap();
    let dir = std::env::temp_dir().join(format!("talia-grid-folder-{}", std::process::id()));
    for case in &cases {
        let name = &case.name;
        write_folder(case.graph.get(), &dir);
        let folder = GridData::from_folder(&dir).unwrap();
        let data = GridData::from_json(case.graph.get()).unwrap();
        assert_eq!(folder.states(), data.states(), "{name}: states");
        assert_eq!(folder.candidates(), data.candidates(), "{name}: candidates");
        assert_eq!(json(&folder.rank_axes()), json(&data.rank_axes()), "{name}");
        assert_eq!(json(&folder.auto_axes()), json(&data.auto_axes()), "{name}");
        for grid in &case.grids {
            let (x, y) = (&grid.x, &grid.y);
            let built = json(&folder.build_grid(x, y));
            assert_eq!(built, json(&data.build_grid(x, y)), "{name}: grid {x} {y}");
            assert_eq!(built, grid.grid, "{name}: grid {x} {y}");
        }
    }
    std::fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_number_is_written_as_javascript_writes_it() {
    for (number, text) in [
        (0.0, "0"),
        (-0.0, "0"),
        (1.5, "1.5"),
        (-12.0, "-12"),
        (1e21, "1e+21"),
        (1e-7, "1e-7"),
        (1.25e-6, "0.00000125"),
        (123456789012345680000.0, "123456789012345680000"),
        (0.1 + 0.2, "0.30000000000000004"),
        (f64::INFINITY, "Infinity"),
    ] {
        assert_eq!(number_text(number), text);
    }
}

#[test]
fn text_reads_as_a_number_as_javascript_reads_it() {
    for (text, number) in [
        ("", 0.0),
        (" 3 ", 3.0),
        ("0x10", 16.0),
        ("0b11", 3.0),
        ("0o7", 7.0),
        (".5", 0.5),
        ("5.", 5.0),
        ("+2", 2.0),
        ("1e1", 10.0),
        ("-Infinity", f64::NEG_INFINITY),
    ] {
        assert_eq!(js_number(text), number, "{text}");
    }
    for text in ["-0x10", "1_000", "inf", "NaN", "1e", ".", "0x", "12a"] {
        assert!(js_number(text).is_nan(), "{text}");
    }
}

#[test]
fn a_value_keeps_the_key_order_of_javascript() {
    let value: Json =
        serde_json::from_str(r#"{"record":"R","fields":{"b":1,"2":3,"1":4,"b":5,"a":-0}}"#)
            .unwrap();
    assert_eq!(format_value(&value), "R(1: 4, 2: 3, b: 5, a: 0)");
    let value: Json =
        serde_json::from_str(r#"{"x":12345678901234567890,"y":[1.0,"\u0001"]}"#).unwrap();
    assert_eq!(
        stringify(&value),
        r#"{"x":12345678901234567000,"y":[1,"\u0001"]}"#
    );
    assert_eq!(object(Vec::new()), Json::Object(Vec::new()));
}

#[test]
fn sibling_axes_with_many_values_keep_the_order_they_are_reached_in() {
    let atoms = |key: &str| (0..6).map(|n| format!("{key}{n}")).collect::<Vec<_>>();
    let graph = serde_json::json!({
        "variables": ["m"],
        "paths": [
            {"variable": 0, "steps": [{"key": "a"}]},
            {"variable": 0, "steps": [{"key": "b"}]},
        ],
        "values": [atoms("a"), atoms("b")],
        "states": (0..6).map(|n| [n, n]).collect::<Vec<_>>(),
        "initial": [0],
        "actions": [{"action": "step", "line": 1}],
        "edges": (0..5).flat_map(|n| [n, n + 1, 0]).collect::<Vec<_>>(),
    });
    let data = GridData::from_json(&graph.to_string()).unwrap();
    let grid = data.build_grid("m[a]", "m[b]");
    let reached = [
        "a0", "b0", "a1", "b1", "a2", "b2", "a3", "b3", "a4", "b4", "a5", "b5",
    ];
    assert_eq!(grid.cols, reached);
    assert_eq!(grid.rows, reached);
}
