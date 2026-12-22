use serde_json::json;

use crate::{
    cover::Features,
    generated::harness::Outcome,
    inductive::{Answer, answer, judge, picks},
    oracle::{Class, jobs_of},
    run::EngineRun,
};

fn run(engine: &str, outcome: Outcome) -> EngineRun {
    EngineRun {
        engine: format!("{engine} inductive"),
        binary: "new".into(),
        command: String::new(),
        outcome,
        killed: false,
        cut: false,
        seconds: 0.0,
        stderr: String::new(),
    }
}

fn report(actual: &str) -> Outcome {
    let jobs = json!([{ "property": "inv", "scenario": "main", "spec": "main", "actual": actual }]);
    Outcome::Report(Vec::new(), json!({ "jobs": jobs }))
}

fn native(actual: &str) -> crate::oracle::Job {
    native_with(actual, 3)
}

fn native_with(actual: &str, transitions: usize) -> crate::oracle::Job {
    let trace = (actual == "Counterexample").then(|| json!({ "steps": vec![0; transitions + 1] }));
    let jobs = json!([{ "property": "inv", "actual": actual, "trace": trace }]);
    jobs_of(&json!({ "jobs": jobs })).remove(0)
}

fn classes(native_actual: &str, answers: &[(&str, &str)]) -> Vec<Class> {
    let runs: Vec<EngineRun> = answers
        .iter()
        .map(|(engine, actual)| run(engine, report(actual)))
        .collect();
    let judged: Vec<_> = runs.iter().map(|r| (r, answer(r, "inv"))).collect();
    judge(
        &native(native_actual),
        &judged,
        &[],
        &mut Features::default(),
    )
    .iter()
    .map(|f| f.class)
    .collect()
}

#[test]
fn a_proof_of_an_invariant_that_native_refutes_is_a_wrong_answer() {
    assert_eq!(
        classes("Counterexample", &[("symbolic", "InductiveHolds")]),
        vec![Class::WrongAnswer]
    );
}

#[test]
fn not_inductive_agrees_with_every_native_answer() {
    assert!(classes("Holds", &[("symbolic", "NotInductive")]).is_empty());
    assert!(classes("Counterexample", &[("symbolic", "NotInductive")]).is_empty());
    assert!(classes("Holds", &[("symbolic", "InductiveHolds")]).is_empty());
}

#[test]
fn two_engines_that_differ_on_one_invariant_are_a_wrong_answer() {
    let found = classes(
        "Holds",
        &[("symbolic", "InductiveHolds"), ("apalache", "NotInductive")],
    );
    assert_eq!(found, vec![Class::WrongAnswer]);
}

fn one(native: crate::oracle::Job, actual: &str) -> Vec<Class> {
    let engine = run("symbolic", report(actual));
    let judged = [(&engine, answer(&engine, "inv"))];
    judge(&native, &judged, &[], &mut Features::default())
        .iter()
        .map(|f| f.class)
        .collect()
}

#[test]
fn a_counterexample_at_init_must_agree_with_native() {
    assert!(one(native_with("Counterexample", 0), "Counterexample").is_empty());
    assert_eq!(
        one(native("Holds"), "Counterexample"),
        vec![Class::WrongAnswer]
    );
    assert_eq!(
        one(native_with("Counterexample", 2), "Counterexample"),
        vec![Class::WrongAnswer]
    );
    assert_eq!(
        one(native_with("Counterexample", 0), "NotInductive"),
        vec![Class::WrongAnswer]
    );
}

#[test]
fn a_native_failure_with_no_trace_is_not_compared_at_init() {
    let no_trace = || {
        let jobs = json!([{ "property": "inv", "actual": "Counterexample" }]);
        jobs_of(&json!({ "jobs": jobs })).remove(0)
    };
    assert_eq!(one(no_trace(), "Counterexample"), vec![Class::NotCompared]);
    assert_eq!(one(no_trace(), "NotInductive"), vec![Class::NotCompared]);
    assert_eq!(one(no_trace(), "InductiveHolds"), vec![Class::WrongAnswer]);
}

#[test]
fn a_run_time_error_in_the_start_state_is_counted_and_is_no_finding() {
    let error = "Talia main.tal:3:4: map lookup key is absent";
    let jobs = json!([{ "property": "inv", "actual": "ToolError", "error": error }]);
    let symbolic = run(
        "symbolic",
        Outcome::Report(Vec::new(), json!({ "jobs": jobs })),
    );
    let apalache = run("apalache", report("NotInductive"));
    assert_eq!(answer(&symbolic, "inv"), Answer::StartStateError);
    let judged = [
        (&symbolic, Answer::StartStateError),
        (&apalache, Answer::NotInductive),
    ];
    assert!(judge(&native("Holds"), &judged, &[], &mut Features::default()).is_empty());
}

#[test]
fn an_indexed_job_answers_for_its_name_without_the_index() {
    let jobs = json!([
        { "property": "cs[0].ok", "actual": "NotInductive" },
        { "property": "cs[1].ok", "actual": "InductiveHolds" },
    ]);
    let symbolic = run(
        "symbolic",
        Outcome::Report(Vec::new(), json!({ "jobs": jobs })),
    );
    assert_eq!(answer(&symbolic, "cs.ok"), Answer::NotInductive);
}

#[test]
fn an_engine_without_an_answer_is_reported() {
    assert_eq!(
        classes("Holds", &[("symbolic", "Timeout")]),
        vec![Class::NoAnswer]
    );
}

#[test]
fn a_name_that_is_not_an_invariant_is_counted_and_is_no_finding() {
    let refused = run(
        "symbolic",
        Outcome::Rejected("--inductive requires the name of an invariant property".into()),
    );
    assert_eq!(answer(&refused, "inv"), Answer::NotAnInvariant);
    let mut features = Features::default();
    let found = judge(
        &native("Holds"),
        &[(&refused, Answer::NotAnInvariant)],
        &[],
        &mut features,
    );
    assert!(found.is_empty());
    assert!(format!("{features:?}").contains("not a state invariant"));
}

#[test]
fn one_holding_and_one_failing_job_are_picked() {
    let jobs = json!([
        { "property": "<structural>", "actual": "Holds" },
        { "property": "a", "actual": "Holds" },
        { "property": "b", "actual": "Holds" },
        { "property": "c", "actual": "Counterexample", "trace": { "steps": [0, 0, 0] } },
        { "property": "d", "actual": "Counterexample", "trace": { "steps": [0] } },
    ]);
    let native = jobs_of(&json!({ "jobs": jobs }));
    let names: Vec<&str> = picks(&native).iter().map(|j| j.property.as_str()).collect();
    assert_eq!(names, vec!["a", "d"]);
}
