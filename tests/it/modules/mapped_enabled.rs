use crate::support;
use serde_json::Value;
use std::collections::BTreeMap;
use std::process::Command;
use talia::{check, modules};

const FIXTURES: &str = "tests/fixtures/refinement/mapped_enabled";

const CASES: [(&str, &[&str], &str, &str, bool); 4] = [
    ("plain.tal", &["c.ready", "own"], "hand.tal", "ready", true),
    (
        "plain_twin.tal",
        &["c.always_on", "stuck"],
        "hand_twin.tal",
        "always_on",
        false,
    ),
    (
        "indexed.tal",
        &["c.ready", "own"],
        "hand_indexed.tal",
        "ready",
        true,
    ),
    (
        "indexed_twin.tal",
        &["c.always_on", "stuck"],
        "hand_indexed_twin.tal",
        "always_on",
        false,
    ),
];

fn report(file: &str, engine: &str, extra: &[&str]) -> Value {
    let path = format!("{FIXTURES}/{file}");
    let mut args = vec!["check", path.as_str(), "--engine", engine];
    args.extend(["--json", "--timeout", "120"]);
    args.extend(extra);
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(&args)
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{file} on {engine}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn jobs<'a>(report: &'a Value, property: &str) -> Vec<&'a Value> {
    let found = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|job| {
            let name = job["property"].as_str().unwrap();
            let plain = match (name.find('['), name.find(']')) {
                (Some(open), Some(close)) => format!("{}{}", &name[..open], &name[close + 1..]),
                _ => name.to_string(),
            };
            plain == property
        })
        .collect::<Vec<_>>();
    assert!(!found.is_empty(), "job {property}: {report:#}");
    found
}

fn trace_length(job: &Value) -> usize {
    job["trace"]["steps"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {job:#}"))
        .len()
}

fn each_case(engine: &str, extra: &[&str], holds: &str) {
    for (model, properties, hand, hand_property, expected) in CASES {
        let by_hand = report(hand, engine, extra);
        let by_hand = jobs(&by_hand, hand_property)[0];
        let wanted = if expected { holds } else { "Counterexample" };
        assert_eq!(by_hand["actual"], wanted, "{hand} on {engine}: {by_hand:#}");
        let mapped = report(model, engine, extra);
        for property in properties {
            for job in jobs(&mapped, property) {
                assert_eq!(
                    job["actual"], by_hand["actual"],
                    "{model} {property} on {engine}: {job:#}"
                );
                if !expected {
                    assert_eq!(
                        trace_length(job),
                        trace_length(by_hand),
                        "{model} {property} on {engine}: {job:#}"
                    );
                }
            }
        }
        if expected {
            assert_eq!(
                jobs(&mapped, "c")[0]["actual"],
                holds,
                "{model}: {mapped:#}"
            );
        }
    }
}

#[test]
fn enabled_under_maps_is_the_guard_by_hand_on_native() {
    each_case("native", &[], "Holds");
}

#[test]
fn enabled_under_maps_is_the_guard_by_hand_on_z3() {
    let test = "enabled_under_maps_is_the_guard_by_hand_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    each_case("symbolic", &["--length", "6"], "BoundedHolds");
}

const CELL: &str = "pub state n: Int\ninit { n = 0 }\npub action go {\n  require n < 2\n  next { n' = n + 1 }\n}\nstep { go }\nspec main {\n  allow Deadlock\n}\n";

fn entry(states: &str, init: &str, mapping: &str) -> String {
    format!(
        "use cell\n{states}\ninst c = cell() maps {{\n{mapping}\n}}\ninit {{\n{init}\n}}\nstep {{ next {{ x' = x }} }}\ninvariant own {{ enabled c.go }}\nspec main {{\n  allow Deadlock\n}}\n"
    )
}

fn compile(cell: &str, model: &str) -> Result<Vec<String>, String> {
    let provider = modules::FileMapProvider::new(BTreeMap::from([
        ("cell.tal".to_string(), cell.to_string()),
        ("model.tal".to_string(), model.to_string()),
    ]))
    .unwrap();
    let loaded = modules::load(&provider, "model.tal").map_err(|error| error.message)?;
    let checked = check::check_with_names(loaded.declarations, loaded.names)
        .map_err(|error| error.message)?;
    Ok(check::warnings(&checked)
        .into_iter()
        .map(|warning| warning.message)
        .collect())
}

fn refused(cell: &str, model: &str, text: &str) {
    assert_eq!(
        compile(cell, model).as_ref().map_err(String::as_str),
        Err(text),
        "{model}"
    );
}

#[test]
fn a_mapping_that_is_not_a_state_is_a_compile_error_of_enabled() {
    for mapping in ["n = 0", "n = 2 * x", "n = x // 2"] {
        refused(
            CELL,
            &entry("state x: Int", "  x = 0", &format!("  {mapping}")),
            &format!(
                "cannot decide enabled c.go: the mapping {mapping} does not reach each next value of n (Talia cannot prove that it does); write n = <a state> or remove the read"
            ),
        );
    }
}

#[test]
fn a_mapping_to_a_state_with_a_range_is_a_compile_error_of_enabled() {
    refused(
        CELL,
        &entry("state x: 0..0", "  x = 0", "  n = x"),
        "cannot decide enabled c.go: the mapping n = x does not reach each next value of n: x has the range 0..0 (Talia cannot prove that x holds each value of n); give x a type with no range or remove the read",
    );
}

#[test]
fn two_mappings_to_one_state_are_a_compile_error_of_enabled() {
    let cell = "pub state a: Int\npub state b: Int\ninit {\n  a = 0\n  b = 0\n}\npub action go {\n  require a == 0\n  next {\n    a' = 1\n    b' = 2\n  }\n}\nstep { go }\nspec main {\n  allow Deadlock\n}\n";
    refused(
        cell,
        &entry("state x: Int", "  x = 0", "  a = x\n  b = x"),
        "cannot decide enabled c.go: the mappings a = x and b = x read the same state x, so they do not reach each next value of the two (Talia cannot prove that they do); map each state to its own state or remove the read",
    );
}

#[test]
fn a_mapping_to_an_element_needs_a_fixed_key() {
    let states = "state x: Int\nstate xs[0..1]: Int";
    let init = "  x = 0\n  xs |-> 0";
    refused(
        CELL,
        &entry(states, init, "  n = xs[x]"),
        "cannot decide enabled c.go: the mapping n = xs[x] does not reach each next value of n (Talia cannot prove that it does); write n = <a state> or remove the read",
    );
    assert_eq!(
        compile(CELL, &entry(states, init, "  n = xs[0]")),
        Ok(vec![])
    );
}

#[test]
fn enabled_inside_the_module_has_the_same_compile_error() {
    let cell = CELL.replace(
        "step { go }\n",
        "step { go }\ninvariant ready { enabled go }\n",
    );
    let model =
        entry("state x: Int", "  x = 0", "  n = 0").replace("invariant own { enabled c.go }\n", "");
    refused(
        &cell,
        &model,
        "cannot decide enabled c.go: the mapping n = 0 does not reach each next value of n (Talia cannot prove that it does); write n = <a state> or remove the read",
    );
}

#[test]
fn a_next_that_can_have_no_path_is_a_compile_error_of_enabled() {
    let cell = "pub state n: Int\ninit { n = 0 }\nupdate bump() {\n  choose {\n    action {\n      require n < 2\n      next { n' = n + 1 }\n    }\n    action {\n      require n > 5\n      next { n' = 0 }\n    }\n  }\n}\npub action go {\n  next { bump() }\n}\nstep { go }\nspec main {\n  allow Deadlock\n}\n";
    refused(
        cell,
        &entry("state x: Int", "  x = 0", "  n = x"),
        "cannot decide enabled c.go: the next of go calls the update bump, which has a require or a choose, so the guard of go can hold where go has no step (Talia cannot prove that it has one); remove the read",
    );
}

#[test]
fn a_mapping_to_a_state_of_a_plain_instance_is_accepted() {
    let store = "pub state v: Int\ninit { v = 0 }\npub action up {\n  require v < 2\n  next { v' = v + 1 }\n}\nstep { up }\nspec main {\n  allow Deadlock\n}\n";
    let model = "use cell\nuse store\ninst s = store()\ninst c = cell() maps {\n  n = s.v\n}\nstep { s.up }\ninvariant own { (enabled c.go) == (s.v < 2) }\nspec main {\n  allow Deadlock\n  refines c\n}\n";
    let provider = modules::FileMapProvider::new(BTreeMap::from([
        ("cell.tal".to_string(), CELL.to_string()),
        ("store.tal".to_string(), store.to_string()),
        ("model.tal".to_string(), model.to_string()),
    ]))
    .unwrap();
    let loaded = modules::load(&provider, "model.tal").unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    assert!(check::warnings(&checked).is_empty());
    let compilation = talia::backend::compile(&checked, "Model").unwrap();
    let report = talia::explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let own = report
        .jobs
        .iter()
        .find(|job| job.property == "own")
        .expect("the job own");
    assert_eq!(own.actual, talia::trace::Actual::Holds, "{own:#?}");
    let two = "pub state a: Int\npub state b: Int\ninit {\n  a = 0\n  b = 0\n}\npub action go {\n  next { a' = 1 }\n}\nstep { go }\nspec main {\n  allow Deadlock\n}\n";
    let provider = modules::FileMapProvider::new(BTreeMap::from([
        ("cell.tal".to_string(), two.to_string()),
        ("store.tal".to_string(), store.to_string()),
        (
            "model.tal".to_string(),
            model
                .replace("  n = s.v\n", "  a = s.v\n  b = s.v\n")
                .replace("  refines c\n", ""),
        ),
    ]))
    .unwrap();
    assert_eq!(
        modules::load(&provider, "model.tal").map(|_| ()).map_err(|error| error.message),
        Err("cannot decide enabled c.go: the mappings a = s.v and b = s.v read the same state s.v, so they do not reach each next value of the two (Talia cannot prove that they do); map each state to its own state or remove the read".to_string())
    );
}

fn fairness_note(engine: &str, extra: &[&str]) {
    let read = |file: &str| std::fs::read_to_string(format!("{FIXTURES}/onto/{file}")).unwrap();
    for (cell, file) in [("cell.tal", "onto.tal"), ("idle.tal", "holds.tal")] {
        let model = read(file)
            .replace("use idle", "use cell")
            .replace("idle()", "cell()");
        assert_eq!(compile(&read(cell), &model), Ok(vec![]), "{file}");
    }
    let failing = report("onto/onto.tal", engine, extra);
    let job = jobs(&failing, "c.fairness")[0];
    assert_eq!(job["actual"], "NotChecked", "{job:#}");
    assert_eq!(job["matched"], false, "{job:#}");
    assert_eq!(
        job["error"],
        "not decided: the trace is a Counterexample by the guard of the fair action, and it can be false: the mapping n = 0 does not reach each next value of n (Talia cannot prove that it does); write n = <a state>",
        "{job:#}"
    );
    assert!(job["trace"]["steps"].is_array(), "{job:#}");
    assert!(job["dependency_note"].is_null(), "{job:#}");
    assert!(
        !failing["warnings"].to_string().contains("can be"),
        "{failing:#}"
    );
    let holding = report("onto/holds.tal", engine, extra);
    let job = jobs(&holding, "c.fairness")[0];
    assert!(
        job["actual"] == "Holds" || job["actual"] == "BoundedHolds",
        "{job:#}"
    );
    assert!(job["error"].is_null(), "{job:#}");
    assert!(
        !holding["warnings"].to_string().contains("can be"),
        "{holding:#}"
    );
    let exact = report("onto/exact.tal", engine, extra);
    let job = jobs(&exact, "c.fairness")[0];
    assert_eq!(job["actual"], "Counterexample", "{job:#}");
    assert!(job["error"].is_null(), "{job:#}");
}

#[test]
fn a_fairness_counterexample_that_can_be_false_is_not_decided_on_native() {
    fairness_note("native", &[]);
}

#[test]
fn the_property_option_selects_one_job_of_a_refinement() {
    for name in ["c", "c.fairness"] {
        let report = report("onto/holds.tal", "native", &["--property", name]);
        let jobs = report["jobs"].as_array().unwrap();
        assert_eq!(jobs.len(), 3, "{report:#}");
        for job in jobs {
            let expected = if job["property"] == name {
                "Holds"
            } else {
                "NotChecked"
            };
            assert_eq!(job["actual"], expected, "{job:#}");
        }
        assert_eq!(jobs[0]["property"], name, "{report:#}");
    }
}

mod tool_tlc {
    use super::*;

    #[test]
    fn a_fairness_counterexample_that_can_be_false_is_not_decided_on_tlc_and_z3() {
        let test = "a_fairness_counterexample_that_can_be_false_is_not_decided_on_tlc_and_z3";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
            || support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test)
        {
            return;
        }
        fairness_note("tlc", &["--workers", "1", "--memory-limit", "1024"]);
        fairness_note("symbolic", &["--length", "6"]);
    }

    #[test]
    fn enabled_under_maps_is_the_guard_by_hand_on_tlc() {
        let test = "enabled_under_maps_is_the_guard_by_hand_on_tlc";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        each_case(
            "tlc",
            &["--workers", "1", "--memory-limit", "1024"],
            "Holds",
        );
    }
}
