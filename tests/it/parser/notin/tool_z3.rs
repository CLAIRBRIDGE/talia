use super::*;

#[test]
fn notin_agrees_with_z3_when_available() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "notin_agrees_with_z3_when_available",
    ) {
        return;
    }
    let (checked, compilation) = checked_fixture();
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        3,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert_membership_jobs(&report, Actual::BoundedHolds);
}
