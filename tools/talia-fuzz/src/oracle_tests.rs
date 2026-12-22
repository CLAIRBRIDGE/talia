use serde_json::json;

use crate::{
    generated::harness::Outcome,
    oracle::{Class, against_native, jobs_of},
    run::EngineRun,
};

fn job(property: &str, actual: &str, steps: Option<usize>) -> serde_json::Value {
    let trace = steps.map(|n| json!({ "steps": vec![0; n] }));
    json!({ "property": property, "scenario": "main", "spec": "main", "actual": actual, "trace": trace })
}

fn run(engine: &str, jobs: Vec<serde_json::Value>) -> EngineRun {
    EngineRun {
        engine: engine.into(),
        binary: "new".into(),
        command: String::new(),
        outcome: Outcome::Report(Vec::new(), json!({ "jobs": jobs })),
        killed: false,
        cut: false,
        seconds: 0.0,
        stderr: String::new(),
    }
}

fn classes(native: Vec<serde_json::Value>, engine: Vec<serde_json::Value>) -> Vec<Class> {
    let native = jobs_of(&json!({ "jobs": native }));
    against_native(&native, &run("symbolic", engine), 5, &[])
        .iter()
        .map(|f| f.class)
        .collect()
}

#[test]
fn the_shortest_failing_trace_of_a_group_decides_the_bound() {
    let native = vec![
        job("cs[0].ok", "Counterexample", Some(9)),
        job("cs[1].ok", "Counterexample", Some(3)),
    ];
    let engine = vec![
        job("cs[0].ok", "BoundedHolds", None),
        job("cs[1].ok", "BoundedHolds", None),
    ];
    assert_eq!(classes(native, engine), vec![Class::WrongAnswer]);
}

#[test]
fn a_failing_trace_longer_than_the_bound_agrees_with_a_bounded_hold() {
    let native = vec![job("p", "Counterexample", Some(9))];
    assert!(classes(native, vec![job("p", "BoundedHolds", None)]).is_empty());
}

#[test]
fn a_native_failure_with_no_trace_is_reported_and_not_passed() {
    let native = vec![job("p", "Counterexample", None)];
    assert_eq!(
        classes(native, vec![job("p", "BoundedHolds", None)]),
        vec![Class::NotCompared]
    );
}

#[test]
fn an_unbounded_engine_that_holds_against_a_native_failure_is_a_wrong_answer() {
    let native = vec![job("p", "Counterexample", None)];
    assert_eq!(
        classes(native, vec![job("p", "Holds", None)]),
        vec![Class::WrongAnswer]
    );
}
