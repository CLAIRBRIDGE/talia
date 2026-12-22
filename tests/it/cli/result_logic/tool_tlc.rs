use super::*;

fn engine_parity(file: &str, arguments: &[&str]) -> (Output, serde_json::Value) {
    let output = check(
        file,
        &[
            arguments,
            &["--engine", "parity", "--json", "--timeout", "60"],
        ]
        .concat(),
    );
    let report = report(&output);
    (output, report)
}

#[test]
fn engine_parity_runs_native_under_tlc_parity() {
    if support::skip_without(
        "Java/TLC",
        talia::trace::discover().is_ok(),
        "engine_parity_runs_native_under_tlc_parity",
    ) {
        return;
    }
    for (file, property, code, actual) in [
        ("invariant_deeper.tal", "not_end", 0, "Deadlock"),
        ("order_deadlock_first.tal", "not_three", 0, "Deadlock"),
        ("order_failure_first.tal", "not_three", 1, "Counterexample"),
        ("step_invariant_deeper.tal", "no_jump", 0, "Deadlock"),
        ("assert_deeper.tal", "not_eleven", 0, "Deadlock"),
        ("error_after_deadlock.tal", "bounded", 0, "Deadlock"),
        ("error_after_violation.tal", "small", 1, "Counterexample"),
        ("tautology_deadlock.tal", "vacuous", 1, "Holds"),
        (
            "temporal_always_before_deadlock.tal",
            "small",
            1,
            "Counterexample",
        ),
        ("temporal_always_after_deadlock.tal", "small", 0, "Deadlock"),
        ("mixed_always_eventually.tal", "mixed", 1, "Counterexample"),
        (
            "temporal_always_init_deadlock.tal",
            "positive",
            1,
            "Counterexample",
        ),
        (
            "temporal_init_violation_deadlock.tal",
            "ready_now",
            1,
            "Counterexample",
        ),
    ] {
        let (output, report) = engine_parity(file, &[]);
        assert_eq!(output.status.code(), Some(code), "{file}: {report}");
        assert_eq!(
            report["comparison"]["engines_disagree_count"], 0,
            "{file}: {report}"
        );
        let results: Vec<_> = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|job| job["property"] == property)
            .collect();
        assert_eq!(results.len(), 2, "{file}: {report}");
        assert!(
            results.iter().all(|job| job["actual"] == actual),
            "{file}: {report}"
        );
    }
}

#[test]
fn engine_parity_agrees_on_a_property_whose_rest_is_always_true() {
    if support::skip_without(
        "Java/TLC",
        talia::trace::discover().is_ok(),
        "engine_parity_agrees_on_a_property_whose_rest_is_always_true",
    ) {
        return;
    }
    for (file, code, actual) in [
        ("tautology_inside_always_holds.tal", 0, "Holds"),
        ("tautology_inside_always.tal", 1, "Counterexample"),
    ] {
        let (output, report) = engine_parity(file, &[]);
        assert_eq!(output.status.code(), Some(code), "{file}: {report}");
        let comparison = &report["comparison"];
        assert_eq!(comparison["engines_disagree_count"], 0, "{file}: {report}");
        assert!(
            comparison["tlc_cannot_check"]
                .as_array()
                .is_none_or(|jobs| jobs.is_empty()),
            "{file}: {report}"
        );
        let results: Vec<_> = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|job| job["property"] == "low")
            .map(|job| job["actual"].as_str().unwrap())
            .collect();
        assert_eq!(results, [actual, actual], "{file}: {report}");
    }
}

#[test]
fn engine_parity_keeps_one_line_for_a_deadlock_result() {
    if support::skip_without(
        "Java/TLC",
        talia::trace::discover().is_ok(),
        "engine_parity_keeps_one_line_for_a_deadlock_result",
    ) {
        return;
    }
    let output = check("invariant_deeper.tal", &["--engine", "parity"]);
    let text = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(0), "{text}");
    assert!(text.contains("✓ not_end reaches a deadlock"), "{text}");
    assert!(!text.contains("deadlock: no action"), "{text}");
}

#[test]
fn tlc_keeps_its_deadlock_lines() {
    if support::skip_without(
        "Java/TLC",
        talia::trace::discover().is_ok(),
        "tlc_keeps_its_deadlock_lines",
    ) {
        return;
    }
    let output = check("deep_report.tal", &["--engine", "tlc", "--timeout", "60"]);
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(text.contains("expected Holds, got Deadlock"), "{text}");
    assert!(!text.contains("deadlock: no action"), "{text}");
}

#[test]
fn tlc_stops_at_a_deadlock_and_native_goes_on_by_default() {
    if support::skip_without(
        "Java/TLC",
        talia::trace::discover().is_ok(),
        "tlc_stops_at_a_deadlock_and_native_goes_on_by_default",
    ) {
        return;
    }
    assert_eq!(
        result("invariant_deeper.tal", &["--engine", "tlc"], "not_end"),
        pair(0, "Deadlock")
    );
    assert_eq!(
        result("invariant_deeper.tal", &["--tlc-parity"], "not_end"),
        result("invariant_deeper.tal", &["--engine", "tlc"], "not_end")
    );
}

#[test]
fn tlc_keeps_a_tautology_beside_a_runtime_error() {
    let test = "tlc_keeps_a_tautology_beside_a_runtime_error";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        return;
    }
    for arguments in [&["--engine", "tlc"][..], &["--tlc-parity"], &[]] {
        let output = check(
            "tautology_error.tal",
            &[arguments, &["--json", "--timeout", "60"]].concat(),
        );
        let report = report(&output);
        assert_eq!(output.status.code(), Some(1), "{arguments:?}: {report}");
        let vacuous = job(&report, "vacuous");
        assert_eq!(
            (&vacuous["actual"], &vacuous["matched"], &vacuous["reason"]),
            (
                &serde_json::json!("Holds"),
                &serde_json::json!(true),
                &serde_json::json!("tautology")
            ),
            "{arguments:?}: {vacuous}"
        );
        let structural = job(&report, "<structural>");
        assert_eq!(
            structural["actual"], "ToolError",
            "{arguments:?}: {structural}"
        );
        assert!(
            structural["error"]
                .as_str()
                .is_some_and(|error| error.contains("division requires a positive divisor")),
            "{arguments:?}: {structural}"
        );
    }
}

type Expected<'a> = (&'a str, &'a str, bool);

fn assert_jobs(file: &str, engine: &str, expected: &[Expected<'_>]) {
    let output = check(file, &["--engine", engine, "--json", "--timeout", "60"]);
    let report = report(&output);
    for (property, actual, tautology) in expected {
        let job = job(&report, property);
        let actual = if engine == "symbolic" && *actual == "Holds" && !tautology {
            "BoundedHolds"
        } else {
            *actual
        };
        assert_eq!(job["actual"], *actual, "{file} on {engine}: {job}");
        assert_eq!(
            job["reason"] == "tautology",
            *tautology,
            "{file} on {engine}: {job}"
        );
    }
}

#[test]
fn tlc_gives_each_temporal_job_its_own_result_beside_a_tautology() {
    let test = "tlc_gives_each_temporal_job_its_own_result_beside_a_tautology";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
        || support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test)
    {
        return;
    }
    let beside: &[Expected<'_>] = &[
        ("low", "Counterexample", false),
        ("fine", "Holds", false),
        ("vacuous", "Holds", true),
    ];
    let cases: [(&str, &[Expected<'_>]); 5] = [
        ("tautology_beside_always.tal", beside),
        ("tautology_before_always.tal", beside),
        (
            "tautology_two.tal",
            &[("low", "Counterexample", false), ("vacuous", "Holds", true)],
        ),
        (
            "tautology_and_reach.tal",
            &[
                ("low", "Counterexample", false),
                ("vacuous", "Holds", true),
                ("two", "Witness", false),
            ],
        ),
        (
            "tautology_always_error.tal",
            &[
                ("early", "Counterexample", false),
                ("late", "ToolError", false),
                ("vacuous", "Holds", true),
                ("<structural>", "ToolError", false),
            ],
        ),
    ];
    for (file, expected) in cases {
        for engine in ["native", "tlc", "symbolic"] {
            assert_jobs(file, engine, expected);
        }
    }
}

#[test]
fn tlc_checks_the_always_part_of_a_property_whose_rest_is_always_true() {
    let test = "tlc_checks_the_always_part_of_a_property_whose_rest_is_always_true";
    if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
        || support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test)
    {
        return;
    }
    for (file, actual, code) in [
        ("tautology_inside_always.tal", "Counterexample", 1),
        ("tautology_inside_always_holds.tal", "Holds", 0),
    ] {
        for engine in ["native", "tlc", "symbolic"] {
            assert_jobs(file, engine, &[("low", actual, false)]);
            let output = check(file, &["--engine", engine, "--timeout", "60"]);
            assert_eq!(output.status.code(), Some(code), "{file} on {engine}");
        }
    }
}
