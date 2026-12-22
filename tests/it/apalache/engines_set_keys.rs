use crate::support;
use serde_json::Value;
use std::process::Command;

fn have_z3(test: &str) -> bool {
    !support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test)
}

fn run(path: &str, engine: &str) -> Value {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", path, "--engine", engine, "--json"])
        .args(["--length", "4", "--timeout", "120"])
        .output()
        .unwrap();
    support::remove_kept_import(&output.stderr);
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{path} on {engine}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn job<'a>(report: &'a Value, spec: &str, property: &str) -> &'a Value {
    let found = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|job| job["spec"] == spec && job["property"] == property)
        .collect::<Vec<_>>();
    assert_eq!(found.len(), 1, "{spec} {property}: {report:#}");
    found[0]
}

fn agree(model: &str, specs: &[&str], holds: &str, fails: &[&str]) {
    let path = format!("tests/fixtures/coverage/set_keys/{model}.tal");
    let native = run(&path, "native");
    let symbolic = run(&path, "symbolic");
    for spec in specs {
        let name = format!("{model} {spec}");
        assert_eq!(job(&native, spec, holds)["actual"], "Holds", "{name}");
        assert_eq!(
            job(&symbolic, spec, holds)["actual"],
            "BoundedHolds",
            "{name} {holds}: {symbolic:#}"
        );
        for property in fails {
            for (engine, report) in [("native", &native), ("symbolic", &symbolic)] {
                let job = job(report, spec, property);
                assert_eq!(
                    job["actual"], "Counterexample",
                    "{name} {property} on {engine}: {job:#}"
                );
                assert_eq!(
                    job["replay"]["checked"], true,
                    "{name} {property} on {engine}: {job:#}"
                );
            }
        }
    }
}

#[test]
fn z3_gives_native_verdicts_for_a_written_map_keyed_by_sets() {
    if !have_z3("z3_gives_native_verdicts_for_a_written_map_keyed_by_sets") {
        return;
    }
    agree("write", &["one", "two", "three"], "within", &["below"]);
}

#[test]
fn z3_gives_native_verdicts_for_a_read_map_keyed_by_sets() {
    if !have_z3("z3_gives_native_verdicts_for_a_read_map_keyed_by_sets") {
        return;
    }
    agree("read", &["one", "two", "three"], "bounded", &["small"]);
}

#[test]
fn z3_gives_native_verdicts_for_a_map_from_sets_to_sets_of_sets() {
    if !have_z3("z3_gives_native_verdicts_for_a_map_from_sets_to_sets_of_sets") {
        return;
    }
    agree("nested", &["two", "three"], "no_self", &["apart"]);
}

#[test]
fn z3_gives_native_verdicts_for_keys_that_hold_a_set() {
    if !have_z3("z3_gives_native_verdicts_for_keys_that_hold_a_set") {
        return;
    }
    agree(
        "structured_keys",
        &["main"],
        "within",
        &["rec_below", "tup_below", "opt_below", "box_below"],
    );
}
