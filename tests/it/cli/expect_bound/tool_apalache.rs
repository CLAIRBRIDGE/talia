use super::*;
use crate::support;

fn apalache(test: &str) -> bool {
    support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test)
}

#[test]
fn apalache_expected_counterexample_beyond_the_length_fails() {
    if apalache("apalache_expected_counterexample_beyond_the_length_fails") {
        return;
    }
    three_steps("apalache");
}

#[test]
fn apalache_expected_deadlock_beyond_the_length_fails() {
    if apalache("apalache_expected_deadlock_beyond_the_length_fails") {
        return;
    }
    let (code, text, report) = check(DEADLOCK_THREE, "apalache", "main", 3);
    assert_eq!(code, Some(1), "{text}");
    assert!(
        text.contains("✗ in_range: expected Deadlock, found none to length 3"),
        "{text}"
    );
    assert_eq!(
        job(&report, "in_range"),
        ("BoundedHolds".into(), serde_json::Value::Bool(false))
    );
    let (code, text, report) = check(DEADLOCK_THREE, "apalache", "main", 4);
    assert_eq!(code, Some(0), "{text}");
    assert_eq!(job(&report, "in_range").0, "Deadlock", "{report}");
}
