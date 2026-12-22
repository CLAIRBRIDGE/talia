use super::*;
use crate::support;

#[test]
fn z3_reports_a_failing_value_that_nothing_reads() {
    if support::skip_without(
        "Z3",
        talia::symbolic::solver::discover().is_ok(),
        "z3_reports_a_failing_value_that_nothing_reads",
    ) {
        return;
    }
    let mut wrong = vec![];
    for (file, _) in MODELS_UNREAD {
        let report = report(&check(file, &["--engine", "symbolic", "--length", "2"]));
        let limit = jobs(&report).iter().any(|job| {
            job["actual"] == "ToolError"
                && job["error"]
                    .as_str()
                    .is_some_and(|error| error.contains("not supported"))
        });
        if !fails(file, &report) && !limit {
            wrong.push(format!("{file}: {report}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
