use super::*;

#[test]
fn temporal_replay_tlc_lassos_when_available() {
    if support::skip_without(
        "Java/TLC",
        talia::trace::discover().is_ok(),
        "temporal_replay_tlc_lassos_when_available",
    ) {
        return;
    }
    let source = fs::read_to_string("tests/fixtures/liveness/ring.tal").unwrap();
    let (checked, compilation) = compile_sources(&[("ring.tal", &source)]);
    let report = talia::trace::check(
        &compilation.artifacts,
        &compilation.source,
        &checked,
        std::time::Duration::from_secs(60),
        false,
    )
    .unwrap();
    let mut checked_lassos = 0;
    for job in &report.jobs {
        assert_ne!(job.actual, Actual::ToolError, "{job:#?}");
        if job.actual == Actual::Counterexample {
            let replay = job.replay.as_ref().unwrap();
            assert!(replay.checked, "{job:#?}");
            assert_eq!(replay.path, Some(true));
            assert_eq!(replay.property, Some(true));
            assert_eq!(replay.fairness, Some(true));
            checked_lassos += 1;
        }
    }
    assert!(checked_lassos > 0);
}

#[test]
fn false_antecedent_liveness_agrees_between_native_and_tlc_when_available() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/liveness/generated_false_implication.tal",
            "--engine",
            "parity",
            "--json",
            "--timeout",
            "60",
            "--no-assumption-check",
        ])
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&output.stdout).into_owned()
        + &String::from_utf8_lossy(&output.stderr);
    if support::skip_without(
        "Java/TLC",
        output.status.success() || !text.contains("cannot run Java/TLC"),
        "false_antecedent_liveness_agrees_between_native_and_tlc_when_available",
    ) {
        return;
    }
    assert!(output.status.success(), "{text}");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    for property in ["live24", "eventually_true", "quantified_true"] {
        let jobs = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|job| job["property"] == property)
            .collect::<Vec<_>>();
        assert_eq!(jobs.len(), 2, "{property}: {text}");
        for job in jobs {
            assert_eq!(job["actual"], "Holds", "{property}: {text}");
        }
    }
}

#[test]
fn liveness_step_atom_errors_on_tlc_when_available() {
    use super::step_errors::*;
    if support::skip_without(
        "Java/TLC",
        talia::trace::discover().is_ok(),
        "liveness_step_atom_errors_on_tlc_when_available",
    ) {
        return;
    }
    let (text, jobs) = step_jobs(STEP_ERROR, &["--engine", "tlc"], &[]);
    let (actual, error) = &jobs["later"];
    assert_eq!(actual, "ToolError", "{text}");
    assert!(error.contains(STEP_ERROR_CAUSE), "{text}");
    let (text, jobs) = step_jobs(STEP_ERROR_STOPPED, &["--engine", "tlc"], &[]);
    assert_eq!(jobs["settles"].0, "Holds", "{text}");
    for (property, expected) in [
        ("box_reads", "ToolError"),
        ("angle_reads", "Counterexample"),
        ("box_false", "Holds"),
        ("angle_true", "Counterexample"),
    ] {
        let arguments = ["--engine", "tlc", "--property", property];
        let (text, jobs) = step_jobs(STEP_NO_CHANGE, &arguments, &[]);
        let (actual, error) = &jobs[property];
        assert_eq!(actual, expected, "{property}: {text}");
        if expected == "ToolError" {
            assert!(
                error.contains("step_no_change.tal:14:50: division requires a positive divisor"),
                "{text}"
            );
        }
    }
}
