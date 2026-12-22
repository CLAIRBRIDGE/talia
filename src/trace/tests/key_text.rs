use super::*;

fn int(value: i64) -> Value {
    Value::Int(value.to_string())
}

fn string(value: &str) -> Value {
    Value::String(value.into())
}

fn atom(value: &str) -> Value {
    Value::Atom(value.into())
}

fn record(name: &str, fields: &[(&str, Value)]) -> Value {
    Value::Record(
        name.into(),
        fields
            .iter()
            .map(|(field, value)| ((*field).into(), value.clone()))
            .collect(),
    )
}

fn key_table() -> Vec<(Value, &'static str, bool)> {
    vec![
        (int(3), "3", true),
        (int(-2), "-2", true),
        (Value::Bool(true), "True", true),
        (Value::Bool(false), "False", true),
        (string("plain"), r#""plain""#, true),
        (string("q\"x"), r#""q\"x""#, true),
        (string("back\\slash"), r#""back\\slash""#, true),
        (string("line\nnext"), r#""line\nnext""#, true),
        (string("tab\tcr\r"), r#""tab\tcr\r""#, true),
        (string("a]b"), r#""a]b""#, true),
        (string("[x"), r#""[x""#, true),
        (string(""), r#""""#, true),
        (atom("Waiting"), "Waiting", true),
        (atom("lib.Waiting"), "lib.Waiting", true),
        (record("Ack", &[]), "Ack", false),
        (
            record("Msg", &[("to", int(1)), ("body", string("x]"))]),
            r#"Msg(to: 1, body: "x]")"#,
            true,
        ),
        (record("Some", &[("value", int(1))]), "Some(1)", true),
        (
            record("Some", &[("value", record("Put", &[("v", int(2))]))]),
            "Some(Put(v: 2))",
            true,
        ),
        (record("None", &[]), "None", false),
        (
            Value::Tuple(vec![atom("Waiting"), int(-1)]),
            "(Waiting, -1)",
            true,
        ),
        (Value::Set(vec![int(1), int(2)]), "{1, 2}", true),
        (Value::Set(vec![]), "{}", true),
        (Value::List(vec![int(1), int(2)]), "[1, 2]", true),
        (Value::List(vec![]), "[]", true),
        (
            Value::Map(vec![(int(1), Value::Bool(true))]),
            "{1: True}",
            true,
        ),
        (Value::Map(vec![]), "{:}", true),
        (
            Value::Map(vec![(
                Value::Set(vec![string("}")]),
                Value::List(vec![Value::Tuple(vec![int(0), string("]")])]),
            )]),
            r#"{{"}"}: [(0, "]")]}"#,
            true,
        ),
    ]
}

#[test]
fn a_key_is_written_in_talia_source_form_and_reads_back() {
    for (value, text, round_trip) in key_table() {
        assert_eq!(value.human(), text, "{value:?}");
        let parsed = parse_key(text).unwrap_or_else(|| panic!("{text} does not parse"));
        if round_trip {
            assert_eq!(parsed, value, "{text}");
        }
        assert_eq!(parsed.human(), text, "{text}");
    }
}

pub(super) const PATH_SPLITS: &[(&str, &str, &[&str])] = &[
    ("pc", "pc", &[]),
    ("lib.seen", "lib.seen", &[]),
    ("ints[-1]", "ints", &["-1"]),
    ("nested[1][2]", "nested", &["1", "2"]),
    (r#"strs["a]b"]"#, "strs", &[r#""a]b""#]),
    (r#"strs["[x"]"#, "strs", &[r#""[x""#]),
    (r#"strs["q\"]x"]"#, "strs", &[r#""q\"]x""#]),
    (r#"strs["back\\"]"#, "strs", &[r#""back\\""#]),
    (r#"strs["line\nnext"]"#, "strs", &[r#""line\nnext""#]),
    (
        r#"recs[Msg(to: 1, body: "x]")]"#,
        "recs",
        &[r#"Msg(to: 1, body: "x]")"#],
    ),
    ("sets[{1, 2}]", "sets", &["{1, 2}"]),
    ("lists[[1, 2]][[]]", "lists", &["[1, 2]", "[]"]),
    ("maps[{:}]", "maps", &["{:}"]),
    ("maps[{1: True}]", "maps", &["{1: True}"]),
    ("tups[(Waiting, -1)]", "tups", &["(Waiting, -1)"]),
    ("opts[Some(1)][None]", "opts", &["Some(1)", "None"]),
    ("a.seen[lib.Waiting]", "a.seen", &["lib.Waiting"]),
];

#[test]
fn a_path_splits_into_its_state_and_keys() {
    for (path, root, keys) in PATH_SPLITS {
        assert_eq!(split_path(path), Some((*root, keys.to_vec())), "{path}");
    }
    for broken in ["", "[1]", "m[1", "m[1]x", "m[(1]", r#"m["a]"#, "m[1)]"] {
        assert_eq!(split_path(broken), None, "{broken}");
    }
}

#[test]
fn a_translated_path_renders_each_key_from_its_translated_value() {
    let mut names = crate::modules::NameTable::default();
    names.insert_core("lib__seen", "lib.seen", "lib.seen");
    names.insert_core("lib__Waiting", "lib.Waiting", "lib.Waiting");
    names.insert_core("lib__Note", "Note", "lib.Note");
    names.insert_generated_alias("Option__T0__Some".into(), "Some".into());
    for (path, displayed) in [
        ("lib__seen[lib__Waiting]", "lib.seen[lib.Waiting]"),
        (
            "lib__seen[Option__T0__Some(value: lib__Waiting)]",
            "lib.seen[Some(lib.Waiting)]",
        ),
        (
            "lib__seen[lib__Note(lib__Waiting: lib__Waiting)]",
            "lib.seen[Note(lib__Waiting: lib.Waiting)]",
        ),
        (
            r#"lib__seen["lib__Waiting]"]"#,
            r#"lib.seen["lib__Waiting]"]"#,
        ),
        (
            "lib__seen[{lib__Waiting: {:}}][(1, lib__Waiting)]",
            "lib.seen[{lib.Waiting: {:}}][(1, lib.Waiting)]",
        ),
    ] {
        assert_eq!(translate_path(path, &names), displayed, "{path}");
    }
}
