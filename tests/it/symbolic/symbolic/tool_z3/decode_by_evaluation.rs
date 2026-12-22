use super::*;

fn map(entries: Vec<(trace::Value, trace::Value)>) -> trace::Value {
    trace::Value::Map(entries)
}

fn atom(name: &str) -> trace::Value {
    trace::Value::Atom(name.into())
}

fn set(members: &[&str]) -> trace::Value {
    trace::Value::Set(members.iter().map(|member| atom(member)).collect())
}

fn replayed_cti(source: &str) -> trace::Report {
    let report = check_inductive(source, "no_hits");
    let job = &report.jobs[0];
    assert_eq!(job.actual, trace::Actual::NotInductive, "{report:#?}");
    let replay = job.replay.as_ref().expect("a replayed trace");
    assert!(replay.checked && replay.fault.is_none(), "{report:#?}");
    report
}

fn start_value(report: &trace::Report, path: &str) -> trace::Value {
    report.jobs[0].trace.as_ref().unwrap().steps[0]
        .changes
        .iter()
        .find(|change| change.path == path)
        .unwrap_or_else(|| panic!("no {path}: {report:#?}"))
        .after
        .clone()
}

#[test]
fn a_cti_of_an_option_a_sum_type_and_a_tuple_decodes_and_replays() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "a_cti_of_an_option_a_sum_type_and_a_tuple_decodes_and_replays",
    ) {
        return;
    }
    let report = replayed_cti(include_str!(
        "../../../../fixtures/symbolic/inductive_sum_arrays.tal"
    ));
    let trace::Value::Record(constructor, fields) = start_value(&report, "chosen") else {
        panic!("{report:#?}")
    };
    assert!(constructor.ends_with("Some"), "{report:#?}");
    assert_eq!(fields, vec![("value".to_owned(), set(&["Busy"]))]);
    assert_eq!(
        start_value(&report, "parcel"),
        trace::Value::Record(
            "Full".into(),
            vec![(
                "items".into(),
                map(vec![(atom("Idle"), trace::Value::Bool(true))])
            )]
        )
    );
    assert_eq!(
        start_value(&report, "pair"),
        trace::Value::Tuple(vec![set(&["Idle", "Busy"]), trace::Value::Bool(true)])
    );
}

#[test]
fn a_cti_of_maps_that_hold_maps_decodes_and_replays() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "a_cti_of_maps_that_hold_maps_decodes_and_replays",
    ) {
        return;
    }
    let report = replayed_cti(include_str!(
        "../../../../fixtures/symbolic/inductive_nested_maps.tal"
    ));
    let value = |path: &str| start_value(&report, path);
    assert_eq!(
        value("grid"),
        map(vec![
            (trace::Value::Int("0".into()), map(vec![])),
            (
                trace::Value::Int("1".into()),
                map(vec![(atom("Busy"), trace::Value::Bool(true))])
            ),
        ])
    );
    assert_eq!(
        value("box"),
        trace::Value::Record(
            "Box".into(),
            vec![
                (
                    "marks".into(),
                    map(vec![(atom("Idle"), trace::Value::Bool(false))])
                ),
                ("on".into(), trace::Value::Bool(true)),
            ]
        )
    );
}
