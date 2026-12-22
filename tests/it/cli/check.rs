use crate::support;

use std::process::{Command, Output};

fn native_selection(arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "examples/public/drafts/simple-execution.tal",
            "--engine",
            "native",
        ])
        .args(arguments)
        .output()
        .unwrap()
}

#[test]
fn native_check_filters_scenarios_and_properties_and_reports_scope() {
    let output = native_selection(&[
        "--scenario",
        "two_workers",
        "--property",
        "consistent_progress",
    ]);
    let output_text = text(&output);
    assert!(output.status.success(), "{output_text}");
    assert!(
        output_text.starts_with("checking 1 of 4 properties (--property consistent_progress)\n"),
        "{output_text}"
    );
    assert!(
        output_text.contains(
            "simple-execution.tal, spec main, scenario two_workers: 13 states, 17 transitions (native)\n✓ consistent_progress holds"
        ),
        "{output_text}"
    );
    assert!(!output_text.contains("three_workers"), "{output_text}");
    assert!(!output_text.contains("Not checked"), "{output_text}");
    assert!(!output_text.contains("everyone_eventually_finishes"));

    let repeated = native_selection(&[
        "--scenario",
        "two_workers",
        "--scenario",
        "three_workers",
        "--property",
        "consistent_progress",
        "--property",
        "<structural>",
        "--json",
    ]);
    let repeated_text = text(&repeated);
    assert!(repeated.status.success(), "{repeated_text}");
    assert!(repeated_text.contains("\"selected\":4,\"total\":12"));
}

#[test]
fn selection_json_keeps_unselected_coverage_without_failing_the_run() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/contracts/swap.tal",
            "--engine",
            "native",
            "--property",
            "sum_preserved",
            "--json",
        ])
        .output()
        .unwrap();
    let output_text = text(&output);
    assert!(output.status.success(), "{output_text}");
    assert!(
        output_text.contains(
            "\"selection\":{\"scenario\":[],\"property\":[\"sum_preserved\"],\"selected\":1,\"total\":3}"
        ),
        "{output_text}"
    );
    assert_eq!(
        output_text.matches("\"reason\":\"not selected\"").count(),
        2
    );
    assert_eq!(output_text.matches("\"actual\":\"NotChecked\"").count(), 2);
    assert!(output_text.contains("\"property\":\"sum_preserved\""));
}

#[test]
fn structural_property_and_simulation_accept_selection() {
    let structural = native_selection(&[
        "--scenario",
        "three_workers",
        "--property",
        "<structural>",
        "--json",
    ]);
    let structural_text = text(&structural);
    assert!(structural.status.success(), "{structural_text}");
    assert!(structural_text.contains("\"property\":\"<structural>\""));
    assert!(structural_text.contains("\"selected\":1,\"total\":12"));

    let simulated = native_selection(&[
        "--scenario",
        "two_workers",
        "--property",
        "consistent_progress",
        "--simulate",
        "1",
        "--depth",
        "1",
        "--seed",
        "1",
        "--json",
    ]);
    let simulated_text = text(&simulated);
    assert_eq!(simulated.status.code(), Some(1), "{simulated_text}");
    assert!(simulated_text.contains("\"selected\":1,\"total\":12"));
    assert!(simulated_text.contains("\"actual\":\"NotViolatedInSimulation\""));
}

#[test]
fn selection_rejects_unknown_names_with_suggestions_and_valid_names() {
    let output = native_selection(&["--scenario", "two_worker"]);
    let output_text = text(&output);
    assert_eq!(output.status.code(), Some(2), "{output_text}");
    assert!(output_text.contains("unknown scenario \"two_worker\""));
    assert!(output_text.contains("Did you mean \"two_workers\"?"));
    assert!(output_text.contains("Valid scenario names:"));

    let output = native_selection(&["--property", "consistent_progres"]);
    let output_text = text(&output);
    assert_eq!(output.status.code(), Some(2), "{output_text}");
    assert!(output_text.contains("Did you mean \"consistent_progress\"?"));
    assert!(output_text.contains("Valid property names:"));
}

#[test]
fn valid_filters_with_no_shared_job_are_an_error() {
    let output = native_selection(&["--scenario", "main", "--property", "consistent_progress"]);
    let output_text = text(&output);
    assert_eq!(output.status.code(), Some(2), "{output_text}");
    assert!(output_text.contains("selection matched zero jobs"));
}

fn check(files: &[&str]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command.arg("check");
    for file in files {
        command.arg(file);
    }
    command
        .args([
            "--engine",
            "tlc",
            "--timeout",
            "60",
            "--no-assumption-check",
        ])
        .output()
        .unwrap()
}

fn check_assumptions(files: &[&str]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command.arg("check");
    for file in files {
        command.arg(file);
    }
    command
        .args(["--engine", "tlc", "--timeout", "60"])
        .output()
        .unwrap()
}

fn text(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

#[test]
fn native_cli_reports_sorted_transition_sites_in_json_and_large_text_runs() {
    let arguments = [
        "check",
        "tests/fixtures/integration/transition-stats.tal",
        "--engine",
        "native",
        "--workers",
        "4",
        "--property",
        "<structural>",
    ];
    let json = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(arguments)
        .arg("--json")
        .output()
        .unwrap();
    let json_text = text(&json);
    assert!(json.status.success(), "{json_text}");
    let report: serde_json::Value = serde_json::from_slice(&json.stdout).unwrap();
    let job = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "<structural>")
        .unwrap();
    assert_eq!(job["states"], 101);
    assert_eq!(job["transitions"], 10_201);
    let sites = job["transitions_by_site"].as_array().unwrap();
    assert_eq!(sites.len(), 1);
    assert_eq!(sites[0]["kind"], "choose");
    assert_eq!(sites[0]["name"], "next_value");
    assert_eq!(sites[0]["location"]["line"], 6);
    assert_eq!(sites[0]["count"], 10_201);
    assert_eq!(sites[0]["percent"], 100.0);

    let human = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(arguments)
        .output()
        .unwrap();
    let human_text = text(&human);
    assert!(human.status.success(), "{human_text}");
    assert!(
        human_text.contains("  most transitions: transition-stats.tal:6 choose next_value (100%)"),
        "{human_text}"
    );

    let small = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/contracts/bool_reflexive.tal",
            "--engine",
            "native",
        ])
        .output()
        .unwrap();
    let small_text = text(&small);
    assert!(small.status.success(), "{small_text}");
    assert!(!small_text.contains("most transitions:"), "{small_text}");
}

fn unavailable(output: &Output) -> bool {
    let output = text(output);
    output.contains("cannot run Java/TLC")
        || output.contains("Java not found")
        || output.contains("TLC jar not found")
        || output.contains("TLC jar checksum mismatch")
        || output.contains("Operation not permitted")
}

mod tool_tlc;
