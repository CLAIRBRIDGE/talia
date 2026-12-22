use super::*;
use crate::support;

fn tlc(test: &str) -> bool {
    support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
}

#[test]
fn tlc_misses_the_failure_with_a_warning_without_the_flag() {
    if tlc("tlc_misses_the_failure_with_a_warning_without_the_flag") {
        return;
    }
    let mut wrong = vec![];
    for (file, kind) in MODELS_UNREAD {
        let report = report(&check(file, &["--engine", "tlc"]));
        let expected = if file.ends_with("r3c_local_short_circuit") {
            "Counterexample"
        } else {
            "Holds"
        };
        let missed = jobs(&report)
            .iter()
            .all(|job| job["actual"] == "Holds" || job["actual"] == expected);
        if !missed || warnings(&report, kind) != 1 {
            wrong.push(format!("{file}: {report}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn tlc_reports_the_located_failure_with_the_flag() {
    if tlc("tlc_reports_the_located_failure_with_the_flag") {
        return;
    }
    let mut wrong = vec![];
    for (file, kind) in MODELS_UNREAD {
        let report = report(&check(file, &["--engine", "tlc", "--strict-tla"]));
        if !fails(file, &report) || warnings(&report, kind) != 0 {
            wrong.push(format!("{file}: {report}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn parity_agrees_on_a_failing_value_that_nothing_reads() {
    if tlc("parity_agrees_on_a_failing_value_that_nothing_reads") {
        return;
    }
    let mut wrong = vec![];
    for (file, _) in MODELS_UNREAD {
        let report = report(&check(file, &["--engine", "parity"]));
        if report["comparison"]["engines_disagree_count"] != 0 || !fails(file, &report) {
            wrong.push(format!("{file}: {report}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
