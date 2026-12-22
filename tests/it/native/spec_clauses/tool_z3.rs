use super::*;

#[test]
fn z3_applies_constraints_and_reports_an_unapplied_view() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "z3_applies_constraints_and_reports_an_unapplied_view",
    ) {
        return;
    }
    let (checked, compilation) = compile_fixture("state");
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        5,
        Duration::from_secs(60),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert!(
        report
            .jobs
            .iter()
            .filter(|job| job.kind != "temporal")
            .all(|job| job.actual == trace::Actual::BoundedHolds),
        "{report:#?}"
    );

    let (checked, compilation) = compile_fixture("view");
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        2,
        Duration::from_secs(60),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert_eq!(
        report.clauses,
        vec!["view counter_view: not applied (bounded search does not merge states)"]
    );

    let (checked, compilation) = compile_fixture("action");
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        5,
        Duration::from_secs(60),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert_action_fixture_bounded(&report);

    let (checked, compilation) = compile_fixture("action-holds");
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        5,
        Duration::from_secs(60),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert_action_holds_fixture_bounded(&report);
}
