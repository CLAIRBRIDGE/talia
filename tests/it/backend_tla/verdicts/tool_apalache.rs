use super::*;
use std::time::Duration;
use talia::trace;

#[test]
fn record_source_and_ordinary_requires_errors_are_located_on_apalache() {
    if support::skip_without(
        "Apalache",
        trace::discover_apalache().is_ok(),
        "record_source_and_ordinary_requires_errors_are_located_on_apalache",
    ) {
        return;
    }
    for (name, message) in [
        ("c2", "division requires a positive divisor"),
        ("requires", "call to 'positive' violates requires"),
        ("requires-step", "call to 'positive' violates requires"),
        ("requires-domain", "call to 'values' violates requires"),
        ("requires-callback", "call to 'positive' violates requires"),
        ("requires-guard", "call to 'positive' violates requires"),
        ("requires-nested", "call to 'gate' violates requires"),
        (
            "requires-accumulator",
            "call to 'combine' violates requires",
        ),
    ] {
        let checked = checked(name);
        let compilation = backend::compile_apalache(&checked, "Model", Some(2)).unwrap();
        let report =
            trace::check_apalache(&compilation.artifacts, &checked, 2, Duration::from_secs(60))
                .unwrap();
        assert!(!report.jobs.is_empty());
        assert!(
            report
                .jobs
                .iter()
                .all(|job| job.actual == trace::Actual::ToolError
                    && job
                        .error
                        .as_deref()
                        .is_some_and(|error| error.contains(message)
                            && error.contains(&format!("{name}.tal:")))),
            "{report:#?}"
        );
    }
}

#[test]
fn requires_in_skipped_expressions_and_disabled_actions_do_not_fail_on_apalache() {
    if support::skip_without(
        "Apalache",
        trace::discover_apalache().is_ok(),
        "requires_in_skipped_expressions_and_disabled_actions_do_not_fail_on_apalache",
    ) {
        return;
    }
    for name in ["requires-lazy", "requires-disabled"] {
        let checked = checked(name);
        let compilation = backend::compile_apalache(&checked, "Model", Some(2)).unwrap();
        let report =
            trace::check_apalache(&compilation.artifacts, &checked, 2, Duration::from_secs(60))
                .unwrap();
        assert!(!report.jobs.is_empty());
        assert!(
            report
                .jobs
                .iter()
                .all(|job| job.actual == trace::Actual::BoundedHolds),
            "{name}: {report:#?}"
        );
    }
}
