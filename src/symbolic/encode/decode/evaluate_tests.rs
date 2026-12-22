use super::*;
use std::collections::HashMap;

const SOURCE: &str = "
type Mode {
  Idle
  Busy
}
type Holder {
  Holder(tags: Set(Mode), n: Int)
}
type Parcel {
  Empty
  Full(items: Set(Mode))
}
state level[{0, 1, 2}]: 0..3
state grid: Map(Bool, Map(Mode, Int))
state held: Holder
state parcel: Parcel
init {
  level |-> 0
  grid = {:}
  held = Holder(tags: {}, n: 0)
  parcel = Empty
}
step { next {} }
";

fn table_evaluator(
    table: HashMap<String, String>,
) -> impl FnMut(&[String]) -> Result<Vec<String>, String> {
    move |terms: &[String]| {
        terms
            .iter()
            .map(|term| {
                table
                    .get(term)
                    .cloned()
                    .ok_or_else(|| format!("asked for a term outside the table: {term}"))
            })
            .collect()
    }
}

fn state_type<'m>(model: &'m core::Model, name: &str) -> &'m ValueType {
    let state = model
        .states
        .iter()
        .find(|state| model.symbol(**state).source_name == name)
        .unwrap();
    model.symbol(*state).ty.as_ref().unwrap()
}

fn int(value: &str) -> trace::Value {
    trace::Value::Int(value.into())
}

#[test]
fn a_fixed_domain_map_is_read_key_by_key() {
    let (_, compilation) = super::super::tests::compile(SOURCE);
    let model = &compilation.source;
    let ty = state_type(model, "level");
    let ValueType::Map(key, value) = ty else {
        unreachable!()
    };
    let domain = map_domain_selector(key, value);
    let values = map_values_selector(key, value);
    let mut table = HashMap::new();
    for (k, v) in [("0", "2"), ("1", "3"), ("2", "3")] {
        table.insert(format!("(select ({domain} s) {k})"), "true".into());
        table.insert(format!("(select ({values} s) {k})"), v.into());
    }
    let keys = ["0", "1", "2"].map(String::from);
    let mut evaluate = table_evaluator(table.clone());
    let decoded = decode_term(&mut evaluate, "s", None, ty, Some(&keys), model, 4).unwrap();
    assert_eq!(
        decoded,
        trace::Value::Map(vec![
            (int("0"), int("2")),
            (int("1"), int("3")),
            (int("2"), int("3")),
        ])
    );
    table.insert(format!("(select ({domain} s) 1)"), "(select x 1)".into());
    let mut evaluate = table_evaluator(table);
    let error = decode_trace_value(
        &mut evaluate,
        "level in state 0",
        "s",
        None,
        ty,
        Some(&keys),
        model,
        4,
    )
    .unwrap_err();
    assert_eq!(
        error,
        "level in state 0: non-Boolean map membership in Z3 model: (select x 1)"
    );
}

#[test]
fn a_sum_type_takes_the_constructor_that_z3_tests_true() {
    let (_, compilation) = super::super::tests::compile(SOURCE);
    let model = &compilation.source;
    let ty = state_type(model, "parcel");
    let ValueType::Record(owner) = ty else {
        unreachable!()
    };
    let ValueType::Set(mode) = &model.records[owner].constructors["Full"][0].1 else {
        unreachable!()
    };
    let ValueType::Enum(mode_owner) = mode.as_ref() else {
        unreachable!()
    };
    let mode_owner = *mode_owner;
    let tester =
        |constructor: &str| format!("((_ is {}) p)", record_constructor(*owner, constructor));
    let items = format!("({} p)", record_selector(*owner, "Full", "items"));
    let table = HashMap::from([
        (tester("Empty"), "false".to_owned()),
        (tester("Full"), "true".to_owned()),
        (
            format!("(select {items} {})", enum_value(mode_owner, "Idle")),
            "true".to_owned(),
        ),
        (
            format!("(select {items} {})", enum_value(mode_owner, "Busy")),
            "false".to_owned(),
        ),
    ]);
    let mut evaluate = table_evaluator(table);
    assert_eq!(
        decode_term(&mut evaluate, "p", None, ty, None, model, 4).unwrap(),
        trace::Value::Record(
            "Full".into(),
            vec![(
                "items".into(),
                trace::Value::Set(vec![trace::Value::Atom("Idle".into())])
            )]
        )
    );
}

#[test]
fn nested_arrays_are_read_key_by_key() {
    let (_, compilation) = super::super::tests::compile(SOURCE);
    let model = &compilation.source;
    let grid = state_type(model, "grid");
    let ValueType::Map(outer_key, inner) = grid else {
        unreachable!()
    };
    let ValueType::Map(mode, int_ty) = inner.as_ref() else {
        unreachable!()
    };
    let ValueType::Enum(owner) = mode.as_ref() else {
        unreachable!()
    };
    let (idle, busy) = (enum_value(*owner, "Idle"), enum_value(*owner, "Busy"));
    let outer_domain = map_domain_selector(outer_key, inner);
    let inner_map = format!(
        "(select ({} g) true)",
        map_values_selector(outer_key, inner)
    );
    let inner_domain = map_domain_selector(mode, int_ty);
    let mut table = HashMap::from([
        (format!("(select ({outer_domain} g) false)"), "false".into()),
        (format!("(select ({outer_domain} g) true)"), "true".into()),
        (
            format!("(select ({inner_domain} {inner_map}) {idle})"),
            "false".into(),
        ),
        (
            format!("(select ({inner_domain} {inner_map}) {busy})"),
            "true".into(),
        ),
        (
            format!(
                "(select ({} {inner_map}) {busy})",
                map_values_selector(mode, int_ty)
            ),
            "(- 7)".into(),
        ),
    ]);
    let held = state_type(model, "held");
    let ValueType::Record(holder) = held else {
        unreachable!()
    };
    let tags = format!("({} h)", record_selector(*holder, "Holder", "tags"));
    table.extend([
        (
            format!("((_ is {}) h)", record_constructor(*holder, "Holder")),
            "true".into(),
        ),
        (format!("(select {tags} {idle})"), "false".into()),
        (format!("(select {tags} {busy})"), "true".into()),
        (
            format!("({} h)", record_selector(*holder, "Holder", "n")),
            "4".into(),
        ),
    ]);
    let mut evaluate = table_evaluator(table);
    let busy_atom = trace::Value::Atom("Busy".into());
    assert_eq!(
        decode_term(&mut evaluate, "g", None, grid, None, model, 4).unwrap(),
        trace::Value::Map(vec![(
            trace::Value::Bool(true),
            trace::Value::Map(vec![(busy_atom.clone(), int("-7"))])
        )])
    );
    assert_eq!(
        decode_term(&mut evaluate, "h", None, held, None, model, 4).unwrap(),
        trace::Value::Record(
            "Holder".into(),
            vec![
                ("tags".into(), trace::Value::Set(vec![busy_atom])),
                ("n".into(), int("4")),
            ]
        )
    );
}

#[test]
fn a_stop_of_z3_during_a_decode_stays_inconclusive() {
    let (_, compilation) = super::super::tests::compile(SOURCE);
    let model = &compilation.source;
    let ty = state_type(model, "level");
    let keys = ["0", "1", "2"].map(String::from);
    for stop in [
        "Z3 timeout after 120 seconds",
        "Z3 exceeded its memory limit of 8 GB",
    ] {
        let mut evaluate = |_: &[String]| -> Result<Vec<String>, String> { Err(stop.into()) };
        let error = decode_trace_value(
            &mut evaluate,
            "level in state 0",
            "s",
            None,
            ty,
            Some(&keys),
            model,
            4,
        )
        .unwrap_err();
        assert_eq!(error, stop);
        assert!(is_inconclusive(&error), "{error}");
    }
}
