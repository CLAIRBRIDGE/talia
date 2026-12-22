use serde_json::Value;
use std::process::{Command, Output};

pub(super) fn check(arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .args(arguments)
        .output()
        .unwrap()
}

pub(super) fn json(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

pub(super) fn jobs<'a>(report: &'a Value, spec: &str) -> Vec<&'a Value> {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|job| job["spec"] == spec && job["reason"] != "not selected")
        .collect()
}

#[test]
fn view_gate_gives_a_normal_verdict_for_a_proved_safe_view() {
    let output = check(&["tests/fixtures/view-safety/hidden_write.tal", "--json"]);
    let report = json(&output);
    assert!(output.status.success(), "{report}");
    let jobs = jobs(&report, "with_view");
    assert!(!jobs.is_empty());
    for job in jobs {
        assert_eq!(job["view"]["state"], "proved_safe", "{job}");
        assert_eq!(job["view"]["applied"], true, "{job}");
        assert!(job["view"].get("conditional").is_none(), "{job}");
        assert_eq!(job["matched"], true, "{job}");
    }
    let text = check(&["tests/fixtures/view-safety/hidden_write.tal"]);
    let text = String::from_utf8_lossy(&text.stdout);
    assert!(
        text.contains("view shown (spec with_view): proved safe"),
        "{text}"
    );
}

#[test]
fn view_gate_marks_an_unknown_view_conditional_and_fails_without_the_flag() {
    let file = "tests/fixtures/view-safety/safe-unknown/tautology_guard.tal";
    let output = check(&[file, "--json"]);
    let report = json(&output);
    assert!(!output.status.success(), "{report}");
    for job in jobs(&report, "main") {
        assert_eq!(job["view"]["state"], "unknown", "{job}");
        assert_eq!(
            job["view"]["conditional"], "conditional on an unverified view v",
            "{job}"
        );
        assert_eq!(job["matched"], false, "{job}");
        assert_eq!(job["view"]["accepted"], false, "{job}");
    }
    let text = check(&[file]);
    let text = String::from_utf8_lossy(&text.stdout);
    assert!(
        text.contains("✗ small: Holds, conditional on an unverified view v"),
        "{text}"
    );
    assert!(
        text.contains("view v is not proved safe: action go reads y, which view v hides"),
        "{text}"
    );
    let accepted = check(&[file, "--json", "--unverified-view"]);
    let report = json(&accepted);
    assert!(accepted.status.success(), "{report}");
    for job in jobs(&report, "main") {
        assert_eq!(
            job["view"]["conditional"], "conditional on an unverified view v",
            "{job}"
        );
        assert_eq!(job["view"]["accepted"], true, "{job}");
    }
    let text = check(&[file, "--unverified-view"]);
    let text = String::from_utf8_lossy(&text.stdout);
    assert!(
        text.contains("• small: Holds, conditional on an unverified view v"),
        "{text}"
    );
}

#[test]
fn view_gate_reports_a_witness_pair_as_an_error() {
    let output = check(&[
        "tests/self/view/merge_count.tal",
        "--json",
        "--unverified-view",
    ]);
    let report = json(&output);
    assert!(!output.status.success(), "{report}");
    let jobs = jobs(&report, "with_cap");
    assert!(!jobs.is_empty());
    for job in jobs {
        assert_eq!(job["actual"], "ToolError", "{job}");
        assert_eq!(job["view"]["state"], "proved_unsafe", "{job}");
        let witness = &job["view"]["witness"];
        assert_eq!(witness["kept"], "x = 2", "{job}");
        assert_eq!(witness["dropped"], "x = 3", "{job}");
        assert_eq!(witness["reached_by"], "inc from x = 2", "{job}");
        assert!(
            job["error"]
                .as_str()
                .unwrap()
                .starts_with("view capped is not safe for spec with_cap"),
            "{job}"
        );
    }
}

#[test]
fn view_gate_does_not_mark_a_simulation() {
    let output = check(&[
        "tests/fixtures/meaning/view_multi.tal",
        "--json",
        "--simulate",
        "5",
        "--depth",
        "5",
        "--seed",
        "1",
    ]);
    let report = json(&output);
    for job in jobs(&report, "main") {
        assert_eq!(job["view"]["applied"], false, "{job}");
        assert!(job["view"].get("conditional").is_none(), "{job}");
    }
}

#[test]
fn view_gate_keeps_one_order_for_an_unverified_view() {
    let file = "tests/self/view/kept_race_slow.tal";
    let mut results = Vec::new();
    for workers in ["1", "4", "4", "4"] {
        let report = json(&check(&[file, "--json", "--workers", workers]));
        let job = jobs(&report, "main")
            .into_iter()
            .find(|job| job["property"] == "never_three")
            .cloned()
            .unwrap();
        results.push((job["actual"].clone(), job["states"].clone()));
    }
    assert!(
        results.windows(2).all(|pair| pair[0] == pair[1]),
        "{results:?}"
    );
}
