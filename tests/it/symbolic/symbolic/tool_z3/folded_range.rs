use super::*;
use std::process::Command;

fn range_warnings(model: &str, engine: &[&str]) -> Vec<serde_json::Value> {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", model, "--json", "--timeout", "120"])
        .args(engine)
        .output()
        .unwrap();
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    report["warnings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|warning| warning["kind"] == "outside_tlc_range")
        .map(|warning| {
            serde_json::json!({
                "message": warning["message"],
                "line": warning["source"]["line"],
                "column": warning["source"]["column"],
            })
        })
        .collect()
}

#[test]
fn a_folded_constant_outside_the_tlc_range_warns_as_on_native() {
    let test = "a_folded_constant_outside_the_tlc_range_warns_as_on_native";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    let guard = "tests/fixtures/symbolic/guard.tal";
    let native = range_warnings(guard, &[]);
    assert_eq!(native.len(), 1, "{native:?}");
    let symbolic = range_warnings(guard, &["--engine", "symbolic", "--length", "4"]);
    assert_eq!(symbolic, native);
    let small = "tests/fixtures/symbolic/guard_in_range.tal";
    assert_eq!(range_warnings(small, &[]), Vec::<serde_json::Value>::new());
    let symbolic = range_warnings(small, &["--engine", "symbolic", "--length", "4"]);
    assert_eq!(symbolic, Vec::<serde_json::Value>::new());
}

#[test]
fn a_folded_constant_warns_only_where_taken_and_at_the_first_place() {
    let test = "a_folded_constant_warns_only_where_taken_and_at_the_first_place";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    let symbolic = ["--engine", "symbolic", "--length", "4"];
    let never = "tests/fixtures/symbolic/guard_never.tal";
    assert_eq!(range_warnings(never, &[]), Vec::<serde_json::Value>::new());
    assert_eq!(
        range_warnings(never, &symbolic),
        Vec::<serde_json::Value>::new()
    );
    let twice = "tests/fixtures/symbolic/guard_twice.tal";
    let native = range_warnings(twice, &[]);
    assert_eq!(native.len(), 1, "{native:?}");
    assert_eq!(native[0]["column"], 24, "{native:?}");
    assert_eq!(range_warnings(twice, &symbolic), native);
}
