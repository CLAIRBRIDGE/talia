use super::*;
use crate::support;

#[test]
fn z3_evaluates_the_filter_of_a_pick_on_every_element() {
    let test = "z3_evaluates_the_filter_of_a_pick_on_every_element";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            &path("pick_after"),
            "--engine",
            "symbolic",
            "--json",
        ])
        .args(["--memory-limit", "4000", "--timeout", "60"])
        .output()
        .unwrap();
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let job = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "p_after")
        .unwrap();
    assert_eq!(job["actual"], "ToolError", "{report:#}");
}
