use serde_json::Value;
use std::process::{Command, Output};

const SAFETY: &str = "tests/fixtures/contracts/bool_reflexive.tal";
const LIVENESS: &str = "tests/fixtures/contracts/strong_fairness.tal";
const UNKNOWN_VIEW: &str = "tests/fixtures/meaning/view_hidden.tal";
const SCOPE: &str = "fixed_seen_keys_with_observed_dimensions";
const FULL: &str = "full states, no fingerprints: ";

fn check(arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .args(arguments)
        .args(["--engine", "native", "--workers", "1", "--color", "never"])
        .output()
        .unwrap()
}

fn text(arguments: &[&str]) -> String {
    String::from_utf8(check(arguments).stdout).unwrap()
}

fn json(arguments: &[&str]) -> Value {
    let mut arguments = arguments.to_vec();
    arguments.push("--json");
    serde_json::from_slice(&check(&arguments).stdout).unwrap()
}

fn fingerprint_warnings(report: &Value) -> Vec<Value> {
    report["warnings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|warning| warning["kind"] == "fingerprint_collision")
        .cloned()
        .collect()
}

fn clauses(report: &Value) -> Vec<String> {
    report["clauses"]
        .as_array()
        .map_or_else(Vec::new, |clauses| {
            clauses
                .iter()
                .map(|clause| clause.as_str().unwrap().to_string())
                .collect()
        })
}

#[test]
fn the_byte_fingerprint_gives_its_reference_bound_and_exact_does_not() {
    for flags in [&[][..], &["--fingerprint"][..]] {
        let mut arguments = vec![SAFETY, "--disable-opt", "incremental-state-encoding"];
        arguments.extend(flags);
        let report = text(&arguments);
        assert!(
            report.contains(
                "fingerprint mode: observed-size reference calculation at most 6 in 10^39"
            ),
            "{report}"
        );
        assert!(report.contains("This number does not bound"), "{report}");
        let report = json(&arguments);
        let warnings = fingerprint_warnings(&report);
        assert_eq!(warnings.len(), 1, "{report}");
        assert_eq!(warnings[0]["states"], 2);
        assert_eq!(warnings[0]["max_state_bytes"], 2);
        assert_eq!(warnings[0]["fingerprint_algorithm"], "polyval_bytes");
        assert_eq!(warnings[0]["polyval_blocks"], 2);
        assert_eq!(warnings[0]["reference_scope"], SCOPE);
        assert!(warnings[0].get("probability").is_none());
        let reference = warnings[0]["reference_bound"].as_f64().unwrap();
        assert!(
            (reference / 5.877_471_754e-39 - 1.0).abs() < 1e-6,
            "{reference:e}"
        );
        assert!(
            clauses(&report)
                .iter()
                .all(|clause| !clause.starts_with(FULL))
        );
    }
    let report = text(&[SAFETY, "--exact"]);
    assert!(!report.contains("fingerprint"), "{report}");
    let report = json(&[SAFETY, "--exact"]);
    assert!(fingerprint_warnings(&report).is_empty(), "{report}");
    assert!(
        clauses(&report)
            .iter()
            .all(|clause| !clause.starts_with(FULL))
    );
}

#[test]
fn incremental_fingerprint_uses_stored_rows_for_the_seen_reference() {
    let report = json(&[SAFETY, "--fingerprint"]);
    let warnings = fingerprint_warnings(&report);
    assert_eq!(warnings.len(), 1, "{report}");
    let warning = &warnings[0];
    assert_eq!(warning["states"], 2);
    assert_eq!(warning["max_state_bytes"], 2);
    assert_eq!(warning["fingerprint_algorithm"], "polyval_fields");
    assert_eq!(warning["reference_scope"], SCOPE);
    assert_eq!(
        warning["uncovered_risks"],
        serde_json::json!(["first_divergence", "replay"])
    );
    assert_eq!(warning["polyval_blocks"], 4);
    assert_eq!(
        warning["reference_bound"].as_f64(),
        Some(4.0 / 2f64.powi(128))
    );
    for field in ["probability", "examined_keys", "classification_keys"] {
        assert!(warning.get(field).is_none());
    }
    let message = warning["message"].as_str().unwrap();
    assert!(message.contains("fixed public keys"), "{message}");
    assert!(message.contains("--exact"), "{message}");
}

#[test]
fn a_stopped_search_does_not_cover_unpublished_candidates() {
    for extra in [
        &[][..],
        &["--disable-opt", "incremental-state-encoding"][..],
    ] {
        let mut args = vec![
            "tests/fixtures/seen_disk/filter_two_parents.tal",
            "--fingerprint",
            "--max-states",
            "2",
        ];
        args.extend(extra.iter().copied());
        let report = json(&args);
        let warnings = fingerprint_warnings(&report);
        assert_eq!(warnings.len(), 1, "{report}");
        let warning = &warnings[0];
        assert_eq!(warning["states"], 2);
        assert_eq!(warning["reference_scope"], SCOPE);
        assert_eq!(
            warning["uncovered_risks"],
            serde_json::json!(["first_divergence", "replay", "incomplete_search"])
        );
        assert!(
            warning["message"]
                .as_str()
                .unwrap()
                .contains("do not cover all candidates")
        );
    }
}

#[test]
fn the_seen_reference_includes_stopped_rows_but_not_raw_classification() {
    let model = "tests/fixtures/constraints/state.tal";
    for (extra, algorithm, blocks) in [
        (&[][..], "polyval_fields", 4.0),
        (
            &["--disable-opt", "classification-cache"][..],
            "polyval_fields",
            4.0,
        ),
        (
            &["--disable-opt", "incremental-state-encoding"][..],
            "polyval_bytes",
            2.0,
        ),
    ] {
        let mut args = vec![model, "--fingerprint", "--property", "below_four"];
        args.extend(extra.iter().copied());
        let report = json(&args);
        let warnings = fingerprint_warnings(&report);
        assert_eq!(warnings.len(), 1, "{report}");
        let warning = &warnings[0];
        let mut risks = vec!["first_divergence", "replay"];
        if extra.is_empty() {
            risks.push("classification");
        }
        assert_eq!(warning["states"], 4, "{report}");
        assert_eq!(warning["fingerprint_algorithm"], algorithm);
        assert_eq!(warning["uncovered_risks"], serde_json::json!(risks));
        assert_eq!(
            warning["reference_bound"].as_f64(),
            Some(6.0 * blocks / 2f64.powi(128))
        );
    }
}

#[test]
fn a_run_that_needs_full_states_keeps_them_and_says_why() {
    let view = [UNKNOWN_VIEW, "--property", "sees_y"];
    for (model, cause) in [
        (
            &[LIVENESS][..],
            "checks liveness, which reads every state again after the search",
        ),
        (
            &view[..],
            "is not proved safe, and its witness search compares full states",
        ),
    ] {
        let report = json(model);
        assert!(fingerprint_warnings(&report).is_empty(), "{report}");
        let lines = clauses(&report);
        assert!(
            lines
                .iter()
                .any(|line| line.starts_with(FULL) && line.ends_with(cause)),
            "{model:?}: {lines:?}"
        );
        let report = text(model);
        assert!(!report.contains("fingerprint mode:"), "{report}");
        assert!(report.contains(FULL), "{report}");
        let report = json(&[model, &["--exact"][..]].concat());
        assert!(
            clauses(&report)
                .iter()
                .all(|clause| !clause.starts_with(FULL))
        );
    }
    let report = json(&[&view[..], &["--no-view"][..]].concat());
    assert_eq!(fingerprint_warnings(&report).len(), 1, "{report}");
}
