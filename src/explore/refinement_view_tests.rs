use super::*;
use crate::budget::{Path, Step as PathStep};

fn path(variable: usize, steps: Vec<PathStep>) -> Path {
    Path { variable, steps }
}

#[test]
fn a_row_decodes_to_the_values_of_its_paths() {
    let field = |record: &str, field: &str| PathStep::Field {
        record: record.into(),
        field: field.into(),
    };
    let key = |key: i64| PathStep::Key {
        key: trace::Value::Int(key.to_string()),
    };
    let graph = KeptGraph {
        variables: vec!["box".into(), "holder".into()],
        paths: vec![
            path(0, vec![key(0), field("Pair", "a")]),
            path(0, vec![key(0), field("Pair", "b")]),
            path(0, vec![key(1), field("Pair", "a")]),
            path(0, vec![key(1), field("Pair", "b")]),
            path(1, vec![]),
            path(1, vec![field("Some", "value")]),
        ],
        values: vec![
            vec![trace::Value::Int("0".into())],
            vec![trace::Value::Bool(false)],
            vec![trace::Value::Int("1".into())],
            vec![trace::Value::Bool(true)],
            vec![trace::Value::Record("None".into(), vec![])],
            vec![trace::Value::Int("2".into())],
        ],
        states: vec![vec![Some(0), Some(0), Some(0), Some(0), None, Some(0)]],
        initial: vec![0],
        actions: vec![],
        edges: vec![],
        traces: Vec::new(),
    };
    let pair = |a: &str, b: bool| {
        trace::Value::Record(
            "Pair".into(),
            vec![
                ("a".into(), trace::Value::Int(a.into())),
                ("b".into(), trace::Value::Bool(b)),
            ],
        )
    };
    let row = &graph_rows(&graph)[0];
    assert_eq!(
        row["box"],
        trace::Value::Map(vec![
            (trace::Value::Int("0".into()), pair("0", false)),
            (trace::Value::Int("1".into()), pair("1", true)),
        ])
    );
    assert_eq!(
        row["holder"],
        trace::Value::Record(
            "Some".into(),
            vec![("value".into(), trace::Value::Int("2".into()))]
        )
    );
}
