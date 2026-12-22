use super::*;

#[test]
fn parity_module_regressions_hold_on_native_and_tlc() {
    for fixture in PARITY_MODULE_FIXTURES {
        let output = check(fixture, "parity", &["--timeout", "60"]);
        let text = output_text(&output);
        if crate::support::skip_when_denied(
            !output.status.success()
                && (text.contains("TLC jar not found")
                    || text.contains("cannot run Java/TLC")
                    || text.contains("Listen failed on port")
                    || text.contains("Operation not permitted")),
            &format!("parity_module_regressions_hold_on_native_and_tlc ({fixture})"),
            "TLC unavailable in this environment",
        ) {
            continue;
        }
        assert!(output.status.success(), "{fixture}: {text}");
        assert_eq!(
            jobs(&output)["comparison"]["engines_disagree_count"],
            0,
            "{fixture}: {text}"
        );
    }
}

#[test]
fn tlc_and_native_agree_on_nested_project_instance_write_when_tlc_is_available() {
    let output = check(NESTED_PROJECT_WRITE_FIXTURE, "parity", &["--timeout", "60"]);
    let text = output_text(&output);
    if crate::support::skip_when_denied(
        !output.status.success()
            && (text.contains("TLC jar not found")
                || text.contains("cannot run Java/TLC")
                || text.contains("Listen failed on port")
                || text.contains("Operation not permitted")),
        "tlc_and_native_agree_on_nested_project_instance_write_when_tlc_is_available",
        "TLC unavailable in this environment",
    ) {
        return;
    }
    assert!(output.status.success(), "{text}");
    let report = jobs(&output);
    assert_eq!(report["comparison"]["engines_disagree_count"], 0, "{text}");
    assert!(
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|job| job["actual"] == "Holds")
            .all(|job| job["states"].as_u64() == Some(2)),
        "{text}"
    );
}

#[test]
fn tlc_and_native_agree_on_instance_access_when_tlc_is_available() {
    for (fixture, expected_states) in INSTANCE_ACCESS_FIXTURES {
        let output = check(fixture, "parity", &["--timeout", "60"]);
        let text = output_text(&output);
        if crate::support::skip_when_denied(
            !output.status.success()
                && (text.contains("TLC jar not found")
                    || text.contains("cannot run Java/TLC")
                    || text.contains("Listen failed on port")
                    || text.contains("Operation not permitted")),
            &format!("tlc_and_native_agree_on_instance_access_when_tlc_is_available ({fixture})"),
            "TLC unavailable in this environment",
        ) {
            continue;
        }
        assert!(output.status.success(), "{fixture}: {text}");
        let report = jobs(&output);
        assert_eq!(report["comparison"]["engines_disagree_count"], 0, "{text}");
        assert!(
            report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|job| job["actual"] == "Holds")
                .all(|job| job["states"].as_u64() == Some(expected_states)),
            "{fixture}: {text}"
        );
    }
}

#[test]
fn tlc_and_native_agree_on_instance_counts_when_tlc_is_available() {
    for (fixture, expected) in [
        ("tests/fixtures/instances/two_channels.tal", 6),
        ("tests/fixtures/instances/indexed_channels.tal", 4),
    ] {
        let output = check(fixture, "parity", &["--timeout", "60"]);
        let text = output_text(&output);
        if crate::support::skip_when_denied(
            !output.status.success()
                && (text.contains("TLC jar not found")
                    || text.contains("cannot run Java/TLC")
                    || text.contains("Listen failed on port")
                    || text.contains("Operation not permitted")),
            &format!("tlc_and_native_agree_on_instance_counts_when_tlc_is_available ({fixture})"),
            "TLC unavailable in this environment",
        ) {
            continue;
        }
        assert!(output.status.success(), "{text}");
        let report = jobs(&output);
        assert_eq!(report["comparison"]["engines_disagree_count"], 0, "{text}");
        assert!(
            report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|job| job["actual"] == "Holds")
                .filter(|job| job["scenario"] == "main" || job["scenario"] == "two")
                .all(|job| job["states"] == expected),
            "{text}"
        );
    }
}

#[test]
fn tlc_and_native_agree_on_module_type_identity_when_tlc_is_available() {
    for fixture in TYPE_IDENTITY_FIXTURES {
        let output = check(fixture, "parity", &["--timeout", "60"]);
        let text = output_text(&output);
        if crate::support::skip_when_denied(
            !output.status.success()
                && (text.contains("TLC jar not found")
                    || text.contains("cannot run Java/TLC")
                    || text.contains("Listen failed on port")
                    || text.contains("Operation not permitted")),
            &format!(
                "tlc_and_native_agree_on_module_type_identity_when_tlc_is_available ({fixture})"
            ),
            "TLC unavailable in this environment",
        ) {
            continue;
        }
        assert!(output.status.success(), "{fixture}: {text}");
        assert_eq!(
            jobs(&output)["comparison"]["engines_disagree_count"],
            0,
            "{fixture}: {text}"
        );
    }
}
