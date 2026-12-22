use super::*;
use crate::support;

fn apalache(test: &str) -> bool {
    support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test)
}

const APALACHE: &[&str] = &["--engine", "apalache", "--memory-limit", "3072"];

#[test]
fn a_reached_unreachable_is_a_located_error_on_apalache() {
    if apalache("a_reached_unreachable_is_a_located_error_on_apalache") {
        return;
    }
    let wrong = reached_wrong(APALACHE, &["reached_temporal"]);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn an_unreached_unreachable_changes_no_verdict_on_apalache() {
    if apalache("an_unreached_unreachable_changes_no_verdict_on_apalache") {
        return;
    }
    let wrong = unreached_wrong(APALACHE, "BoundedHolds");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    let report = report("unreached_requires", APALACHE);
    assert_eq!(
        job(&report, "requiresok")["actual"],
        "BoundedHolds",
        "{report}"
    );
}
