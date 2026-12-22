use crate::support;

use std::process::{Command, Output};

const REPROS: &str = "tests/self/result_logic/repros";

fn check(file: &str, arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(format!("{REPROS}/{file}"))
        .args(arguments)
        .output()
        .unwrap()
}

fn report(output: &Output) -> serde_json::Value {
    serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", String::from_utf8_lossy(&output.stdout)))
}

fn job<'a>(report: &'a serde_json::Value, property: &str) -> &'a serde_json::Value {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .unwrap_or_else(|| panic!("no job {property}: {report}"))
}

fn result(file: &str, arguments: &[&str], property: &str) -> (i32, String) {
    let output = check(file, &[arguments, &["--json", "--timeout", "60"]].concat());
    let report = report(&output);
    (
        output.status.code().unwrap(),
        job(&report, property)["actual"].as_str().unwrap().into(),
    )
}

fn pair(code: i32, actual: &str) -> (i32, String) {
    (code, actual.into())
}

#[test]
fn deep_error_keeps_the_results_found_before_it_and_fails_the_run() {
    let output = check("error_after_deadlock.tal", &["--json", "--timeout", "60"]);
    assert_eq!(output.status.code(), Some(1));
    let report = report(&output);
    for property in ["bounded", "<structural>"] {
        let job = job(&report, property);
        assert_eq!(job["actual"], "Deadlock", "{job}");
        assert_eq!(job["matched"], false, "{job}");
        assert_eq!(job["reason"], "search stopped: no failure found", "{job}");
        let error = job["error"].as_str().unwrap();
        assert!(error.contains("the search stopped"), "{error}");
        assert!(error.contains("division"), "{error}");
    }

    let output = check(
        "error_after_violation.tal",
        &["--property", "small", "--json", "--timeout", "60"],
    );
    assert_eq!(output.status.code(), Some(1));
    let selected = self::report(&output);
    let small = job(&selected, "small");
    assert_eq!(small["actual"], "Counterexample", "{small}");
    assert_eq!(small["matched"], false, "{small}");
    assert!(small["trace"].is_object(), "{small}");
}

#[test]
fn deep_error_gives_tool_error_to_a_job_with_no_result() {
    let output = check("error_after_violation.tal", &["--json", "--timeout", "60"]);
    assert_eq!(output.status.code(), Some(1));
    let report = report(&output);
    assert_eq!(job(&report, "small")["actual"], "Counterexample");
    let structural = job(&report, "<structural>");
    assert_eq!(structural["actual"], "ToolError", "{structural}");
    assert!(
        structural["error"].as_str().unwrap().contains("division"),
        "{structural}"
    );
}

#[test]
fn deep_error_matches_a_job_that_found_its_expected_result_before_it() {
    let output = check("error_after_violation.tal", &["--json", "--timeout", "60"]);
    assert_eq!(output.status.code(), Some(1));
    let report = report(&output);
    let small = job(&report, "small");
    assert_eq!(small["matched"], true, "{small}");
    assert!(
        small["error"].is_null() && small["reason"].is_null(),
        "{small}"
    );
    assert!(small["trace"].is_object(), "{small}");
    assert_eq!(job(&report, "<structural>")["matched"], false);

    let output = check("error_after_violation.tal", &["--timeout", "60"]);
    let text = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(text.contains("✓ small has a counterexample "), "{text}");
    assert!(!text.contains("and the search stopped"), "{text}");
    assert!(text.contains("division"), "{text}");
}

#[test]
fn temporal_failure_in_the_initial_state_wins_over_a_deadlock() {
    let output = check(
        "temporal_init_violation_deadlock.tal",
        &["--json", "--timeout", "60"],
    );
    assert_eq!(output.status.code(), Some(1));
    let report = report(&output);
    let ready_now = job(&report, "ready_now");
    assert_eq!(ready_now["actual"], "Counterexample", "{ready_now}");
    assert_eq!(ready_now["trace"]["steps"].as_array().unwrap().len(), 1);
    assert_eq!(job(&report, "<structural>")["actual"], "Deadlock");
}

#[test]
fn always_that_fails_in_the_initial_state_wins_over_a_deadlock() {
    assert_eq!(
        result("temporal_always_init_deadlock.tal", &[], "positive"),
        pair(1, "Counterexample")
    );
    assert_eq!(
        result(
            "temporal_always_init_deadlock.tal",
            &["--tlc-parity"],
            "positive"
        ),
        pair(1, "Counterexample")
    );
}

#[test]
fn temporal_failure_after_the_initial_state_keeps_the_deadlock() {
    assert_eq!(
        result("expect_deadlock_passes.tal", &[], "reaches_nine"),
        pair(0, "Deadlock")
    );
}

#[test]
fn always_that_fails_at_any_depth_wins_over_a_deadlock() {
    let output = check(
        "temporal_always_before_deadlock.tal",
        &["--json", "--timeout", "60"],
    );
    assert_eq!(output.status.code(), Some(1));
    let report = report(&output);
    let small = job(&report, "small");
    assert_eq!(small["actual"], "Counterexample", "{small}");
    assert_eq!(small["trace"]["steps"].as_array().unwrap().len(), 2);
    assert_eq!(
        result("mixed_always_eventually.tal", &[], "mixed"),
        pair(1, "Counterexample")
    );
}

#[test]
fn tlc_parity_keeps_the_search_order_for_a_deep_always() {
    assert_eq!(
        result(
            "temporal_always_before_deadlock.tal",
            &["--tlc-parity"],
            "small"
        ),
        pair(1, "Counterexample")
    );
    assert_eq!(
        result("temporal_always_after_deadlock.tal", &[], "small"),
        pair(1, "Counterexample")
    );
    assert_eq!(
        result(
            "temporal_always_after_deadlock.tal",
            &["--tlc-parity"],
            "small"
        ),
        pair(0, "Deadlock")
    );
}

#[test]
fn deadlock_text_prints_one_block_and_says_what_each_job_knows() {
    let output = check("deep_report.tal", &["--timeout", "60"]);
    let text = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(1), "{text}");
    for line in [
        "✗ deadlock: no action is enabled in the last state\n",
        "  If this stop is correct, add `allow Deadlock` to the spec.\n",
        "✗ fails_deep has a counterexample",
        "✗ holds_always: no failure in 7 states, but the deadlock blocks a pass",
        "✗ never_found: no witness in 7 states, but the deadlock blocks a result",
        "✗ eventually_done: not checked because of the deadlock",
        "  With `allow Deadlock`, this property has a counterexample.\n",
        "✗ eventually_true: not checked because of the deadlock",
        "  With `allow Deadlock`, this property holds.\n",
    ] {
        assert!(text.contains(line), "{line}: {text}");
    }
    assert_eq!(text.matches("  1 stop (").count(), 1, "{text}");
    assert!(!text.contains("types and ranges"), "{text}");
    assert!(!text.contains("got Deadlock"), "{text}");
}

#[test]
fn deadlock_json_keeps_each_trace_and_the_results() {
    let output = check("deep_report.tal", &["--json", "--timeout", "60"]);
    assert_eq!(output.status.code(), Some(1));
    let report = report(&output);
    for (property, actual, reason) in [
        ("<structural>", "Deadlock", "no failure found"),
        ("holds_always", "Deadlock", "no failure found"),
        ("never_found", "Deadlock", "no witness found"),
        (
            "eventually_done",
            "Deadlock",
            "not checked; has a counterexample with allow Deadlock",
        ),
        (
            "eventually_true",
            "Deadlock",
            "not checked; holds with allow Deadlock",
        ),
        ("fails_deep", "Counterexample", "deadlock reachable"),
    ] {
        let job = job(&report, property);
        assert_eq!(job["actual"], actual, "{job}");
        assert_eq!(job["reason"], reason, "{job}");
        assert!(job["trace"].is_object(), "{job}");
    }
}

#[test]
fn expected_deadlock_keeps_its_short_line_and_a_neutral_block() {
    let output = check("expect_deadlock_passes.tal", &["--timeout", "60"]);
    let text = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(0), "{text}");
    assert_eq!(
        text.matches("• deadlock: no action is enabled in the last state\n")
            .count(),
        1,
        "{text}"
    );
    assert!(!text.contains('✗'), "{text}");
    assert!(!text.contains("If this stop is correct"), "{text}");
    assert!(
        text.contains("✓ types and ranges reach a deadlock"),
        "{text}"
    );
    assert!(text.contains("✓ bounded reaches a deadlock"), "{text}");
    assert!(
        text.contains("  With `allow Deadlock`, this property has a counterexample.\n"),
        "{text}"
    );
}

#[test]
fn deadlock_hint_needs_a_complete_search_and_the_default_path() {
    let output = check("deep_report.tal", &["--tlc-parity", "--timeout", "60"]);
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(!text.contains("With `allow Deadlock`"), "{text}");
    assert!(!text.contains("deadlock: no action"), "{text}");
    assert!(text.contains("got Deadlock"), "{text}");
}

#[test]
fn tautology_holds_with_a_deadlock() {
    let output = check("tautology_deadlock.tal", &["--json", "--timeout", "60"]);
    assert_eq!(output.status.code(), Some(1));
    let report = report(&output);
    let vacuous = job(&report, "vacuous");
    assert_eq!(vacuous["actual"], "Holds", "{vacuous}");
    assert_eq!(vacuous["reason"], "tautology", "{vacuous}");
}

#[test]
fn timeout_after_a_deadlock_says_that_the_search_stopped_and_fails_the_run() {
    let output = check("expect_deadlock_timeout.tal", &["--timeout", "1"]);
    let text = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(text.contains("✗ not_far: no failure in "), "{text}");
    assert!(text.contains("states before the search stopped"), "{text}");
    assert_eq!(text.matches("• deadlock: ").count(), 1, "{text}");
    assert_eq!(
        text.matches("the search stopped at the timeout").count(),
        1,
        "{text}"
    );
    assert_eq!(text.matches("  1 stop_here").count(), 1, "{text}");
}

#[test]
fn tlc_parity_reports_the_deadlock_that_comes_before_a_deeper_failure() {
    assert_eq!(
        result("invariant_deeper.tal", &[], "not_end"),
        pair(1, "Counterexample")
    );
    assert_eq!(
        result("invariant_deeper.tal", &["--tlc-parity"], "not_end"),
        pair(0, "Deadlock")
    );
    for (file, property) in [
        ("step_invariant_deeper.tal", "no_jump"),
        ("assert_deeper.tal", "not_eleven"),
    ] {
        assert_eq!(
            result(file, &[], property),
            pair(1, "Counterexample"),
            "{file}"
        );
        assert_eq!(
            result(file, &["--tlc-parity"], property),
            pair(0, "Deadlock"),
            "{file}"
        );
    }
    assert_eq!(result("reach_deeper.tal", &[], "far").1, "Witness");
    assert_eq!(
        result("reach_deeper.tal", &["--tlc-parity"], "far").1,
        "Deadlock"
    );
}

#[test]
fn tlc_parity_stops_the_search_once_no_job_can_change() {
    let states = |arguments: &[&str]| {
        let output = check(
            "invariant_deeper.tal",
            &[arguments, &["--json", "--timeout", "60"]].concat(),
        );
        job(&report(&output), "not_end")["states"].as_u64().unwrap()
    };
    assert!(states(&["--tlc-parity"]) < states(&[]));
}

#[test]
fn tlc_parity_compares_the_state_being_expanded_not_the_depth() {
    for workers in ["1", "8"] {
        let arguments = ["--tlc-parity", "--workers", workers];
        assert_eq!(
            result("order_deadlock_first.tal", &arguments, "not_three"),
            pair(0, "Deadlock"),
            "workers {workers}"
        );
        assert_eq!(
            result("order_failure_first.tal", &arguments, "not_three"),
            pair(1, "Counterexample"),
            "workers {workers}"
        );
    }
}

#[test]
fn tlc_parity_ignores_an_error_or_a_timeout_after_the_deciding_event() {
    assert_eq!(
        result("error_after_deadlock.tal", &["--tlc-parity"], "bounded"),
        pair(0, "Deadlock")
    );
    assert_eq!(
        result(
            "error_after_violation.tal",
            &["--tlc-parity", "--property", "small"],
            "small"
        ),
        pair(0, "Counterexample")
    );
    let output = check(
        "expect_deadlock_timeout.tal",
        &["--tlc-parity", "--timeout", "1"],
    );
    let text = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(0), "{text}");
    assert!(!text.contains("the search stopped"), "{text}");
}

#[test]
fn tlc_parity_gives_the_error_only_to_a_job_with_no_earlier_event() {
    let output = check(
        "error_after_violation.tal",
        &["--tlc-parity", "--json", "--timeout", "60"],
    );
    assert_eq!(output.status.code(), Some(1));
    let report = report(&output);
    let small = job(&report, "small");
    assert_eq!(small["actual"], "Counterexample", "{small}");
    assert_eq!(small["matched"], true, "{small}");
    let structural = job(&report, "<structural>");
    assert_eq!(structural["actual"], "ToolError", "{structural}");
    assert!(
        structural["error"].as_str().unwrap().contains("division"),
        "{structural}"
    );
}

#[test]
fn tlc_parity_keeps_results_decided_before_the_search() {
    assert_eq!(
        result(
            "temporal_init_violation_deadlock.tal",
            &["--tlc-parity"],
            "ready_now"
        ),
        pair(1, "Counterexample")
    );
    assert_eq!(
        result("tautology_deadlock.tal", &["--tlc-parity"], "vacuous"),
        pair(1, "Holds")
    );
}

mod tool_tlc;
