use super::*;
use crate::support;

fn z3(test: &str) -> bool {
    support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test)
}

const Z3: &[&str] = &["--engine", "symbolic", "--memory-limit", "4000"];

#[test]
fn a_reached_unreachable_is_a_located_error_on_z3() {
    if z3("a_reached_unreachable_is_a_located_error_on_z3") {
        return;
    }
    let wrong = reached_wrong(Z3, &["reached_view"]);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn an_unreached_unreachable_changes_no_verdict_on_z3() {
    if z3("an_unreached_unreachable_changes_no_verdict_on_z3") {
        return;
    }
    let wrong = unreached_wrong(Z3, "BoundedHolds");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    let report = report("unreached_requires", Z3);
    assert_eq!(
        job(&report, "requiresok")["actual"],
        "BoundedHolds",
        "{report}"
    );
}
