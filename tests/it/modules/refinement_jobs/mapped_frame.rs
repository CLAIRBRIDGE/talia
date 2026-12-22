use crate::support;
use serde_json::Value;
use std::process::Command;

const FIXTURES: &str = "tests/fixtures/refinement/mapped_frame";

const CASES: [(&str, &str, &[&str]); 4] = [
    ("pass.tal", "pass_twin.tal", &["inc", "jump"]),
    ("sum.tal", "sum_twin.tal", &["leap"]),
    ("indexed.tal", "indexed_twin.tal", &["inc", "bad"]),
    ("half.tal", "half_twin.tal", &["inc", "leap"]),
];

fn failing_name(twin: &str) -> &'static str {
    if twin == "indexed_twin.tal" {
        "a[1].by_one"
    } else {
        "a.by_one"
    }
}

fn talia(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(args)
        .output()
        .unwrap()
}

fn check(file: &str, engine: &str, extra: &[&str]) -> Value {
    let path = format!("{FIXTURES}/{file}");
    let mut args = vec!["check", path.as_str(), "--engine", engine];
    args.extend(["--json", "--timeout", "120"]);
    args.extend(extra);
    let output = talia(&args);
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{file} on {engine}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn job<'a>(report: &'a Value, property: &str) -> &'a Value {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .unwrap_or_else(|| panic!("job {property}: {report:#}"))
}

fn actual(report: &Value, property: &str) -> String {
    job(report, property)["actual"]
        .as_str()
        .unwrap()
        .to_string()
}

fn trace_actions(report: &Value, property: &str) -> Vec<String> {
    job(report, property)["trace"]["steps"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace for {property}: {report:#}"))
        .iter()
        .skip(1)
        .map(|step| step["action"]["name"].as_str().unwrap().to_string())
        .collect()
}

fn each_case(engine: &str, extra: &[&str], holds: &str, refinement: bool) {
    for (model, twin, steps) in CASES {
        let failing = failing_name(twin);
        let report = check(model, engine, extra);
        assert_eq!(actual(&report, "a.by_one"), holds, "{model}: {report:#}");
        if refinement {
            assert_eq!(actual(&report, "a"), holds, "{model}: {report:#}");
        }
        if model == "pass.tal" {
            assert_eq!(actual(&report, "reads_by_one"), holds, "{report:#}");
        }
        let report = check(twin, engine, extra);
        assert_eq!(
            actual(&report, failing),
            "Counterexample",
            "{twin}: {report:#}"
        );
        let actions = trace_actions(&report, failing);
        assert_eq!(actions.len(), steps.len(), "{twin}: {actions:?}");
        for (action, step) in actions.iter().zip(steps) {
            assert!(action.ends_with(step), "{twin}: {actions:?}");
        }
    }
}

#[test]
fn a_mapped_step_invariant_checks_only_steps_that_change_a_mapped_value_on_native() {
    each_case("native", &[], "Holds", true);
}

fn nested(engine: &str, extra: &[&str], holds: &str) {
    let report = check("nested.tal", engine, extra);
    assert_eq!(actual(&report, "outer.inner.by_one"), holds, "{report:#}");
    assert_eq!(actual(&report, "outer"), holds, "{report:#}");
}

const TLC_OPTIONS: [&str; 4] = ["--workers", "1", "--memory-limit", "1024"];
const Z3_OPTIONS: [&str; 2] = ["--length", "6"];

fn mapped_instances(report: &Value, property: &str) -> Vec<String> {
    let steps = job(report, property)["trace"]["steps"].as_array().unwrap();
    steps
        .last()
        .and_then(|step| step["mapped"].as_object())
        .map(|mapped| mapped.keys().cloned().collect())
        .unwrap_or_default()
}

#[test]
fn a_mapped_step_invariant_has_its_frame_in_native_simulation() {
    let simulate = ["--simulate", "300", "--depth", "8", "--seed", "7"];
    for (model, twin, _) in CASES {
        let report = check(model, "native", &simulate);
        assert_eq!(
            actual(&report, "a.by_one"),
            "NotViolatedInSimulation",
            "{model}: {report:#}"
        );
        let report = check(twin, "native", &simulate);
        assert_eq!(
            actual(&report, failing_name(twin)),
            "Counterexample",
            "{twin}: {report:#}"
        );
    }
}

fn marked_edges(file: &str) -> Vec<String> {
    let path = format!("{FIXTURES}/{file}");
    let output = talia(&["view", "--json", "--graph", "--max-states", "1000", &path]);
    assert!(output.status.success(), "{output:?}");
    let view: Value = serde_json::from_slice(&output.stdout).unwrap();
    let edges = view["graph"]["edges"]
        .as_array()
        .unwrap_or_else(|| panic!("graph edges: {view:#}"));
    assert!(!edges.is_empty(), "{view:#}");
    edges
        .iter()
        .filter(|edge| {
            edge["marks"].as_array().is_some_and(|marks| {
                marks
                    .iter()
                    .any(|mark| mark == "a.by_one" || mark == "a__by_one")
            })
        })
        .map(|edge| edge["action"].as_str().unwrap_or_default().to_string())
        .collect()
}

#[test]
fn a_mapped_step_invariant_has_its_frame_in_the_state_graph() {
    assert_eq!(marked_edges("pass.tal"), Vec::<String>::new());
    let marked = marked_edges("pass_twin.tal");
    assert!(
        !marked.is_empty() && marked.iter().all(|action| action.ends_with("jump")),
        "{marked:?}"
    );
}

#[test]
fn a_mapped_step_invariant_checks_only_steps_that_change_a_mapped_value_on_z3() {
    if support::skip_without(
        "Z3",
        talia::symbolic::solver::discover().is_ok(),
        "a_mapped_step_invariant_checks_only_steps_that_change_a_mapped_value_on_z3",
    ) {
        return;
    }
    each_case("symbolic", &["--length", "6"], "BoundedHolds", true);
}

#[test]
fn the_frame_of_a_mapped_step_invariant_gives_no_prime_warning() {
    let report = check("prime_text.tal", "native", &[]);
    let warnings = report["warnings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|warning| warning["kind"] == "non_canonical_prime")
        .count();
    assert_eq!(warnings, 0, "{report:#}");
    assert_eq!(actual(&report, "a"), "Holds", "{report:#}");
}

mod tool_tlc {
    use super::*;

    #[test]
    fn a_mapped_step_invariant_of_a_nested_instance_fails_at_a_wrong_step() {
        for (engine, extra) in [
            ("native", &[][..]),
            ("tlc", &TLC_OPTIONS[..]),
            ("symbolic", &Z3_OPTIONS[..]),
        ] {
            let report = check("nested_twin.tal", engine, extra);
            assert_eq!(
                actual(&report, "outer.inner.by_one"),
                "Counterexample",
                "{report:#}"
            );
            let actions = trace_actions(&report, "outer.inner.by_one");
            assert_eq!(actions.len(), 2, "{actions:?}");
            assert!(actions[1].ends_with("jump"), "{actions:?}");
            assert_eq!(
                mapped_instances(&report, "outer.inner.by_one"),
                ["outer", "outer.inner"],
                "{engine}: {report:#}"
            );
        }
    }

    #[test]
    fn a_mapped_step_invariant_checks_only_steps_that_change_a_mapped_value_on_tlc() {
        if support::skip_without(
            "Java/TLC",
            talia::trace::discover().is_ok(),
            "a_mapped_step_invariant_checks_only_steps_that_change_a_mapped_value_on_tlc",
        ) {
            return;
        }
        each_case(
            "tlc",
            &["--workers", "1", "--memory-limit", "1024"],
            "Holds",
            true,
        );
    }

    #[test]
    fn a_mapped_step_invariant_of_a_nested_instance_has_the_frame_of_its_own_instance() {
        let test = "a_mapped_step_invariant_of_a_nested_instance_has_the_frame_of_its_own_instance";
        nested("native", &[], "Holds");
        if !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            nested("tlc", &TLC_OPTIONS, "Holds");
        }
        if !support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
            nested("symbolic", &Z3_OPTIONS, "BoundedHolds");
        }
    }

    #[test]
    fn the_trace_of_each_nesting_of_mapped_instances_shows_each_instance() {
        let cases: [(&str, &str, &[&str]); 2] = [
            (
                "nested_indexed_twin.tal",
                "small",
                &["outer", "outer.inner[0]", "outer.inner[1]"],
            ),
            (
                "three_twin.tal",
                "top.mid.inner.by_one",
                &["top", "top.mid", "top.mid.inner"],
            ),
        ];
        let test = "the_trace_of_each_nesting_of_mapped_instances_shows_each_instance";
        let mut engines = vec![("native", &[][..])];
        if !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            engines.push(("tlc", &TLC_OPTIONS[..]));
        }
        if !support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
            engines.push(("symbolic", &Z3_OPTIONS[..]));
        }
        for (engine, extra) in engines {
            for (model, property, instances) in cases {
                let report = check(model, engine, extra);
                assert_eq!(
                    actual(&report, property),
                    "Counterexample",
                    "{model} {engine}: {report:#}"
                );
                assert_eq!(
                    mapped_instances(&report, property),
                    instances,
                    "{model} {engine}: {report:#}"
                );
            }
        }
    }
}

mod tool_apalache {
    use super::*;

    #[test]
    fn a_mapped_step_invariant_checks_only_steps_that_change_a_mapped_value_on_apalache() {
        if support::skip_without(
            "Apalache",
            talia::trace::discover_apalache().is_ok(),
            "a_mapped_step_invariant_checks_only_steps_that_change_a_mapped_value_on_apalache",
        ) {
            return;
        }
        each_case(
            "apalache",
            &["--length", "6", "--memory-limit", "3072"],
            "BoundedHolds",
            false,
        );
    }
}
