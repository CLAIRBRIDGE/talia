use super::*;
use trace::Actual::{BoundedHolds, Counterexample, ToolError};

#[test]
fn scenario_parameters_keep_distinct_values_and_replay() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "scenario_parameters_keep_distinct_values_and_replay",
    ) {
        return;
    }
    let report = fixed_domain_report("tests/fixtures/symbolic/scenario-definitions.tal", "1");
    let jobs = report["jobs"].as_array().unwrap();
    assert_eq!(jobs.len(), 6, "{report}");
    for (scenario, key, value) in [("first", "A", 3), ("second", "B", 7)] {
        let job = |property| {
            jobs.iter()
                .find(|j| j["scenario"] == scenario && j["property"] == property)
                .unwrap_or_else(|| panic!("missing {scenario} / {property}: {report}"))
        };
        for property in ["<structural>", "parameters_agree"] {
            assert_eq!(job(property)["actual"], "BoundedHolds", "{report}");
        }
        let failure = job("still_zero");
        assert_eq!(failure["actual"], "Counterexample", "{failure}");
        assert_eq!(failure["replay"]["checked"], true, "{failure}");
        assert_eq!(
            fixed_domain_value(failure, 0, "slots"),
            &serde_json::json!({"map": [{"key": key, "value": value}]}),
        );
        assert_eq!(fixed_domain_value(failure, 1, "observed"), value);
        assert_eq!(
            failure["trace"]["steps"][1]["action"]["arguments"],
            serde_json::json!([{"name": "value", "value": value, "role": "argument"}]),
        );
    }
}

#[test]
fn scenario_parameter_range_error_keeps_its_location() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "scenario_parameter_range_error_keeps_its_location",
    ) {
        return;
    }
    let fixture = "tests/fixtures/contracts/range_parameter_violation.tal";
    let report = fixed_domain_report(fixture, "1");
    let job = fixed_domain_job(&report, "<structural>");
    assert_eq!(job["actual"], "ToolError", "{job}");
    assert!(
        job["error"].as_str().is_some_and(|error| {
            error.ends_with(&format!(
                "{fixture}:1:14: limit is outside its declared range"
            ))
        }),
        "{job}"
    );
}

fn fixed_domain_report(fixture: &str, length: &str) -> serde_json::Value {
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(fixture)
        .args(["--engine", "symbolic", "--length", length, "--json"])
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{fixture}: {error}: {}",
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn fixed_domain_job<'a>(report: &'a serde_json::Value, property: &str) -> &'a serde_json::Value {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .unwrap_or_else(|| panic!("missing {property}: {report}"))
}

fn fixed_domain_changes(job: &serde_json::Value, step: usize) -> &[serde_json::Value] {
    job["trace"]["steps"][step]["changes"].as_array().unwrap()
}

fn fixed_domain_value<'a>(
    job: &'a serde_json::Value,
    step: usize,
    path: &str,
) -> &'a serde_json::Value {
    &fixed_domain_changes(job, step)
        .iter()
        .find(|change| change["path"] == path)
        .unwrap_or_else(|| panic!("missing {path} at depth {step}: {job}"))["after"]
}

#[test]
fn fixed_domain_choices_reads_equality_and_fairness() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "fixed_domain_choices_reads_equality_and_fairness",
    ) {
        return;
    }
    let report = fixed_domain_report("tests/fixtures/symbolic/fixed-domain-paths.tal", "3");
    for (property, key, write) in [
        ("initial_zero", 0, None),
        ("initial_one", 1, None),
        ("first_write", 1, Some(("slots[0]", 10))),
        ("second_write", 1, Some(("slots[1]", 20))),
        ("always_equal", 0, Some(("slots[1]", 20))),
    ] {
        let job = fixed_domain_job(&report, property);
        let expected = if property == "always_equal" {
            "Counterexample"
        } else {
            "Witness"
        };
        assert_eq!(job["actual"], expected, "{job}");
        assert_eq!(job["replay"]["checked"], true, "{job}");
        let map = serde_json::json!({"map": [{"key": 0, "value": key}, {"key": 1, "value": 3}]});
        assert_eq!(fixed_domain_value(job, 0, "slots"), &map);
        assert_eq!(fixed_domain_value(job, 0, "same"), &map);
        assert_eq!(
            fixed_domain_value(job, 0, "flags"),
            &serde_json::json!({"map": [{"key": false, "value": false}, {"key": true, "value": true}]})
        );
        assert_eq!(
            fixed_domain_value(job, 0, "sides"),
            &serde_json::json!({"map": [{"key": "Left", "value": true}, {"key": "Right", "value": false}]})
        );
        if let Some((path, value)) = write {
            assert_eq!(fixed_domain_value(job, 1, path), value);
            assert_eq!(fixed_domain_changes(job, 1).len(), 2, "{job}");
        }
    }
    for property in [
        "initial_equal",
        "changed_unequal",
        "untaken_write",
        "stutter_keeps_map",
        "symbolic_read",
        "key_types",
        "makes_progress",
    ] {
        let job = fixed_domain_job(&report, property);
        assert_eq!(job["actual"], "BoundedHolds", "{job}");
    }
}

#[test]
fn fixed_domain_mapped_and_nested_values() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "fixed_domain_mapped_and_nested_values",
    ) {
        return;
    }
    let report = fixed_domain_report("tests/fixtures/instances/fixed-domain-mapped/main.tal", "2");
    let job = fixed_domain_job(&report, "target");
    assert_eq!(job["actual"], "BoundedHolds", "{job}");
    let report = fixed_domain_report("tests/fixtures/contracts/nested_maps.tal", "2");
    for property in ["untouched_row", "untouched_cell"] {
        let job = fixed_domain_job(&report, property);
        assert_eq!(job["actual"], "BoundedHolds", "{job}");
    }
    let job = fixed_domain_job(&report, "written");
    assert_eq!(job["actual"], "Witness", "{job}");
    assert_eq!(job["replay"]["checked"], true, "{job}");
    let row = serde_json::json!({"map": [{"key": 0, "value": false}, {"key": 1, "value": false}]});
    assert_eq!(
        fixed_domain_value(job, 0, "grid"),
        &serde_json::json!({"map": [{"key": 0, "value": row}, {"key": 1, "value": row}]})
    );
    assert_eq!(fixed_domain_value(job, 1, "grid[0][1]"), true);
    assert_eq!(fixed_domain_changes(job, 1).len(), 1, "{job}");
}

#[test]
fn fixed_domain_errors_keep_their_location_and_text() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "fixed_domain_errors_keep_their_location_and_text",
    ) {
        return;
    }
    let cases = [
        (
            "tests/fixtures/symbolic/fixed-domain-symbolic-miss.tal",
            "3",
            ":10:11: map lookup key is absent",
        ),
        (
            "tests/fixtures/contracts/indexed_domain_violation.tal",
            "1",
            ":3:15: indexed update is outside the fixed domain",
        ),
        (
            "tests/fixtures/contracts/replacement_removes_key.tal",
            "1",
            ":1:1: flags does not have its declared fixed key set",
        ),
        (
            "tests/fixtures/contracts/missing_initial_key.tal",
            "1",
            ":1:1: flags does not have its declared fixed key set",
        ),
        (
            "tests/fixtures/symbolic/fixed-domain-second-error.tal",
            "1",
            ":2:1: second does not have its declared fixed key set",
        ),
        (
            "tests/fixtures/contracts/fixed_domain_replacement_violation.tal",
            "1",
            ":2:1: d does not have its declared fixed key set",
        ),
    ];
    for (fixture, length, message) in cases {
        let report = fixed_domain_report(fixture, length);
        let job = fixed_domain_job(&report, "<structural>");
        assert_eq!(job["actual"], "ToolError", "{job}");
        assert!(
            job["error"]
                .as_str()
                .is_some_and(|error| error.ends_with(&format!("{fixture}{message}"))),
            "{job}"
        );
    }
}

#[test]
fn nondeterministic_initial_rows_check_values_on_each_path() {
    let report = check_source(
        include_str!("../../../../fixtures/symbolic/key-slots-init-choice.tal"),
        1,
    );
    assert_eq!(actual(&report, "first"), Counterexample, "{report:#?}");
    assert_eq!(actual(&report, "last"), Counterexample, "{report:#?}");
}

#[test]
fn nested_growth_checks_new_values_and_full_domains() {
    let report = check_source(
        include_str!("../../../../fixtures/symbolic/key-slots-grow-row.tal"),
        1,
    );
    assert_eq!(
        actual(&report, "fresh_value"),
        Counterexample,
        "{report:#?}"
    );
    assert_eq!(actual(&report, "extra_key"), BoundedHolds, "{report:#?}");
}

#[test]
fn nested_key_boundary_models_at_three_bounds() {
    let cases: &[(&str, &[(&str, trace::Actual)])] = &[
        (
            include_str!("../../../../fixtures/symbolic/key-slots-common-init.tal"),
            &[
                ("row_matches_tag", BoundedHolds),
                ("first_visible", Counterexample),
            ],
        ),
        (
            include_str!("../../../../fixtures/symbolic/key-slots-step-choice.tal"),
            &[
                ("selected_value", BoundedHolds),
                ("first_value", Counterexample),
            ],
        ),
        (
            include_str!("../../../../fixtures/symbolic/key-slots-untaken-write.tal"),
            &[("row_unchanged", BoundedHolds)],
        ),
        (
            include_str!("../../../../fixtures/symbolic/key-slots-shrink-row.tal"),
            &[("shrunk", BoundedHolds), ("old_domain", Counterexample)],
        ),
        (
            include_str!("../../../../fixtures/symbolic/key-slots-absent-row.tal"),
            &[("required_row", ToolError)],
        ),
        (
            include_str!("../../../../fixtures/symbolic/key-slots-bool-row.tal"),
            &[("written", BoundedHolds), ("wrong_value", Counterexample)],
        ),
    ];
    for bound in 1..=3 {
        for (source, expected) in cases {
            let report = check_source(source, bound);
            for (property, expected) in *expected {
                assert_eq!(&actual(&report, property), expected, "{report:#?}");
            }
        }
    }
}

#[test]
fn nested_indexed_invariants_return_replayed_counterexamples() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "nested_indexed_invariants_return_replayed_counterexamples",
    ) {
        return;
    }
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg("tests/fixtures/instances/key-slots-nested/main.tal")
        .args([
            "--engine",
            "symbolic",
            "--length",
            "6",
            "--timeout",
            "120",
            "--json",
        ])
        .output()
        .unwrap();
    let report: serde_json::Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", String::from_utf8_lossy(&output.stderr)));
    let jobs = report["jobs"].as_array().unwrap();
    let indexed = jobs.iter().find(|job| {
        let name = job["property"].as_str().unwrap();
        name.starts_with("os[") && name.contains("].bs[") && name.ends_with("].ok")
    });
    let root = jobs.iter().find(|job| job["property"] == "rok");
    for job in [indexed, root] {
        let job = job.unwrap_or_else(|| panic!("missing counterexample: {report}"));
        assert_eq!(job["actual"], "Counterexample", "{job}");
        assert_eq!(job["replay"]["checked"], true, "{job}");
        assert_eq!(job["replay"]["steps"], 2, "{job}");
    }
}
