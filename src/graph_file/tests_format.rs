use super::tests::{folder, int, round_trip, sample};
use super::*;
use crate::budget::Step;
use crate::trace::Value;
use parquet::basic::{Encoding as PageEncoding, Type as PhysicalType};
use parquet::file::reader::{FileReader, SerializedFileReader};
use serde_json::json;

fn key(value: Value) -> Step {
    Step::Key { key: value }
}

fn action(name: &str, line: usize) -> Action {
    Action {
        action: name.into(),
        line,
    }
}

fn mixed() -> Graph {
    let path = |variable, steps| Path { variable, steps };
    Graph {
        variables: vec!["n".into(), "m".into(), "r".into(), "s".into()],
        paths: vec![
            path(0, Vec::new()),
            path(1, vec![key(Value::String("1".into()))]),
            path(1, vec![key(int(1))]),
            path(
                2,
                vec![Step::Field {
                    record: "Point".into(),
                    field: "x".into(),
                }],
            ),
            path(3, Vec::new()),
        ],
        values: vec![
            vec![int(0), int(5), int(-3)],
            vec![Value::String("a".into()), Value::Bool(true)],
            vec![Value::List(vec![int(1)]), Value::Sequence(vec![int(1)])],
            vec![Value::Int("123456789012345678901234".into()), int(7)],
            Vec::new(),
        ],
        states: vec![
            vec![Some(0), Some(0), Some(0), Some(0), None],
            vec![Some(2), None, Some(1), Some(1), None],
            vec![Some(1), Some(1), None, None, None],
        ],
        initial: vec![0],
        actions: vec![action("step", 3), action("step", 9), action("reset", 7)],
        edges: vec![[0, 1, 0], [1, 2, 1], [2, 0, 2], [0, 2, 1]],
        traces: Vec::new(),
    }
}

#[test]
fn every_encoding_reads_back_as_the_graph() {
    let graph = mixed();
    let file = round_trip("mixed", &graph);
    assert_eq!(file.states, graph.states);
    let edges: Vec<[usize; 3]> = file
        .edges
        .iter()
        .map(|edge| edge.map(|id| id as usize))
        .collect();
    assert_eq!(edges, graph.edges);
    let meta: serde_json::Value = serde_json::from_str(&file.meta).unwrap();
    assert_eq!(
        meta["columns"],
        json!([
            {"name": "n", "encoding": "int"},
            {"name": "m[1]", "encoding": "text", "texts": ["\"a\"", "True"]},
            {"name": "m[1]#2", "encoding": "json"},
            {
                "name": "r.x",
                "encoding": "text",
                "texts": ["123456789012345678901234", "7"]
            },
            {"name": "s", "encoding": "int"},
        ])
    );
    assert_eq!(
        meta["actions"],
        serde_json::to_value(&graph.actions).unwrap()
    );
}

fn table_columns(file: &std::path::Path) -> Vec<(String, PhysicalType, bool)> {
    let reader = SerializedFileReader::new(fs::File::open(file).unwrap()).unwrap();
    let group = reader.metadata().row_group(0);
    group
        .columns()
        .iter()
        .map(|column| {
            let dictionary = column.encodings().any(|encoding| {
                matches!(
                    encoding,
                    PageEncoding::PLAIN_DICTIONARY | PageEncoding::RLE_DICTIONARY
                )
            });
            let name = column.column_descr().name().to_owned();
            (name, column.column_type(), dictionary)
        })
        .collect()
}

#[test]
fn the_tables_have_named_columns_of_their_types() {
    let dir = folder("schema-types");
    write(&dir, &mixed(), &[], "r").unwrap();
    let (int, text) = (PhysicalType::INT64, PhysicalType::BYTE_ARRAY);
    let names = ["n", "m[1]", "m[1]#2", "r.x", "s"].map(String::from);
    let types = [int, text, text, text, int];
    let expected: Vec<_> = names
        .into_iter()
        .zip(types)
        .map(|(n, t)| (n, t, true))
        .collect();
    assert_eq!(table_columns(&dir.join(STATES_FILE)), expected);
    let (id, text) = (PhysicalType::INT32, PhysicalType::BYTE_ARRAY);
    assert_eq!(
        table_columns(&dir.join(STEPS_FILE)),
        vec![
            ("from".into(), id, false),
            ("to".into(), id, false),
            ("action".into(), text, true),
            ("line".into(), id, true),
        ]
    );
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_cell_that_meta_does_not_list_is_refused() {
    let dir = folder("unlisted");
    write(&dir, &sample(), &[], "r").unwrap();
    let meta = fs::read_to_string(dir.join(META_FILE)).unwrap();
    for (from, to, wanted) in [
        (
            r#""texts":["True"]"#,
            r#""texts":["False"]"#,
            "column \"m[b]\"",
        ),
        (
            r#""values":[[0,1]"#,
            r#""values":[[0,2]"#,
            "column \"m[a]\"",
        ),
        (
            r#"{"action":"step","line":3}"#,
            r#"{"action":"step","line":4}"#,
            "row 0",
        ),
    ] {
        assert!(meta.contains(from), "{from}");
        fs::write(dir.join(META_FILE), meta.replace(from, to)).unwrap();
        let error = read(&dir).err().unwrap();
        assert!(error.contains(wanted), "{error}");
        assert!(error.contains(table::NOT_A_VALUE), "{error}");
    }
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_folder_that_could_not_read_back_is_not_written() {
    let dir = folder("ambiguous");
    write(&dir, &sample(), &[], "earlier").unwrap();
    let before: Vec<Vec<u8>> = [STATES_FILE, STEPS_FILE, META_FILE]
        .map(|name| fs::read(dir.join(name)).unwrap())
        .into();
    let mut graph = sample();
    graph.actions[1] = graph.actions[0].clone();
    let error = write(&dir, &graph, &[], "r").err().unwrap();
    assert!(error.contains("listed twice"), "{error}");
    let after: Vec<Vec<u8>> = [STATES_FILE, STEPS_FILE, META_FILE]
        .map(|name| fs::read(dir.join(name)).unwrap())
        .into();
    assert!(
        before == after,
        "a failed write changed the folder of the earlier run"
    );
    let parent = dir.parent().unwrap();
    let name = dir.file_name().unwrap().to_string_lossy().into_owned();
    assert!(
        fs::read_dir(parent).unwrap().all(|entry| {
            let entry = entry.unwrap().file_name().to_string_lossy().into_owned();
            !entry.starts_with(&format!("{name}.talia-"))
        }),
        "a temporary folder is left"
    );
    let other = folder("not-a-graph");
    fs::create_dir_all(&other).unwrap();
    fs::write(other.join("notes.txt"), "mine").unwrap();
    let error = write(&other, &sample(), &[], "r").err().unwrap();
    assert!(error.contains("not a graph folder"), "{error}");
    assert_eq!(fs::read_to_string(other.join("notes.txt")).unwrap(), "mine");
    fs::remove_dir_all(&other).unwrap();
    let columns = [Column {
        name: "x".into(),
        cells: Cells::Json(vec!["1".into(), "1".into()]),
    }];
    let states = vec![vec![Some(0)]];
    let error = write_parts(&dir, &columns, &states, &[], &[], &json!({}))
        .err()
        .unwrap();
    assert!(error.contains("same cell"), "{error}");
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_path_is_named_as_the_workbench_names_it() {
    let keys = [
        (int(12), "12"),
        (
            Value::Int("12345678901234567890".into()),
            "12345678901234567000",
        ),
        (Value::Int(format!("1{}", "0".repeat(22))), "1e+22"),
        (Value::String("a b".into()), "a b"),
        (Value::Atom("Idle".into()), "Idle"),
        (Value::Bool(false), "false"),
        (
            Value::Tuple(vec![int(1), Value::String("x".into())]),
            "(1, x)",
        ),
        (
            Value::Record("P".into(), vec![("x".into(), int(1))]),
            "P(x: 1)",
        ),
        (Value::Record("None".into(), Vec::new()), "None"),
        (Value::Set(vec![int(1), int(2)]), "{1, 2}"),
        (Value::Map(Vec::new()), "{}"),
        (Value::Map(vec![(int(1), Value::Bool(true))]), "{1: true}"),
        (Value::Sequence(vec![int(1)]), "[1]"),
    ];
    let variables = ["m".to_owned()];
    for (value, text) in keys {
        let path = Path {
            variable: 0,
            steps: vec![key(value)],
        };
        assert_eq!(path_name(&variables, &path), format!("m[{text}]"));
    }
    let path = Path {
        variable: 0,
        steps: vec![
            key(int(1)),
            Step::Field {
                record: "R".into(),
                field: "f".into(),
            },
            key(Value::Atom("k".into())),
        ],
    };
    assert_eq!(path_name(&variables, &path), "m[1].f[k]");
    let names = ["a", "a", "a#2", "a", "b"].map(String::from).to_vec();
    assert_eq!(columns::unique(names), ["a", "a#2", "a#2#2", "a#3", "b"]);
}

#[test]
fn fields_of_one_name_in_two_record_kinds_get_the_kind() {
    let field = |record: &str, field: &str| Path {
        variable: 0,
        steps: vec![Step::Field {
            record: record.into(),
            field: field.into(),
        }],
    };
    let graph = Graph {
        variables: vec!["last".into()],
        paths: vec![
            field("Promise", "ballot"),
            field("Accepted", "ballot"),
            field("Accepted", "value"),
        ],
        ..Graph::default()
    };
    assert_eq!(
        columns::column_names(&graph),
        ["last.Promise.ballot", "last.Accepted.ballot", "last.value"]
    );
}
