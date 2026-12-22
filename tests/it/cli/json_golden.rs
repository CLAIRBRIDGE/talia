#![cfg(unix)]

use std::{path::Path, process::Command};

fn check(arguments: &[&str], expected_status: i32, golden: &str) {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(arguments)
        .args(["--memory-limit", "2048"])
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(expected_status),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        String::from_utf8(output.stdout).unwrap(),
        golden,
        "serde output changed the pinned wire bytes"
    );
}

#[test]
fn report_json_matches_goldens_byte_for_byte() {
    check(
        &[
            "check",
            "tests/fixtures/contracts/bool_reflexive.tal",
            "--engine",
            "native",
            "--deterministic",
            "--json",
        ],
        0,
        include_str!("../../golden/check_pass.json"),
    );
    check(
        &[
            "check",
            "tests/fixtures/contracts/fixed_domain_replacement_violation.tal",
            "--engine",
            "native",
            "--deterministic",
            "--property",
            "<structural>",
            "--timeout",
            "5",
            "--json",
        ],
        1,
        include_str!("../../golden/check_counterexample.json"),
    );
    check(
        &[
            "check",
            "tests/fixtures/contracts/strong_fairness.tal",
            "--engine",
            "native",
            "--deterministic",
            "--scenario",
            "weak",
            "--property",
            "eventually_taken",
            "--timeout",
            "20",
            "--json",
        ],
        0,
        include_str!("../../golden/check_liveness_lasso.json"),
    );
    check(
        &[
            "check",
            "tests/fixtures/contracts/swap.tal",
            "--engine",
            "native",
            "--deterministic",
            "--property",
            "sum_preserved",
            "--timeout",
            "10",
            "--json",
        ],
        0,
        include_str!("../../golden/check_not_checked.json"),
    );
}

#[test]
fn external_engine_reports_match_pre_serde_goldens_byte_for_byte() {
    let missing = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TALIA_APALACHE", "/definitely/missing/apalache")
        .args([
            "check",
            "tests/fixtures/contracts/bool_reflexive.tal",
            "--engine",
            "apalache",
            "--property",
            "reflexive",
            "--memory-limit",
            "3072",
            "--json",
        ])
        .output()
        .unwrap();
    assert_eq!(missing.status.code(), Some(1));
    assert_eq!(
        String::from_utf8(missing.stdout).unwrap(),
        include_str!("../../golden/check_tool_error.json")
    );

    let fake = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/golden/fake-apalache.sh");
    let bounded = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TALIA_APALACHE", fake)
        .args([
            "check",
            "tests/fixtures/contracts/bool_reflexive.tal",
            "--engine",
            "apalache",
            "--property",
            "reflexive",
            "--length",
            "7",
            "--memory-limit",
            "3072",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(bounded.status.success());
    assert_eq!(
        String::from_utf8(bounded.stdout).unwrap(),
        include_str!("../../golden/check_apalache_bounded.json")
    );
}
