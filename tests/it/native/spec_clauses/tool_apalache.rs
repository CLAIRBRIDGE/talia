use super::*;

#[test]
fn apalache_applies_constraints_and_reports_an_unapplied_view() {
    if support::skip_without(
        "Apalache",
        trace::discover_apalache().is_ok(),
        "apalache_applies_constraints_and_reports_an_unapplied_view",
    ) {
        return;
    }
    let path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/constraints/state.tal");
    let source = std::fs::read_to_string(&path).unwrap();
    let checked = check::check(parser::parse(path.to_str().unwrap(), &source).unwrap()).unwrap();
    let compilation = backend::compile_apalache(&checked, "ConstraintApalache", Some(5)).unwrap();
    assert!(
        compilation
            .artifacts
            .jobs
            .iter()
            .all(|job| !job.config.contains("CONSTRAINT "))
    );
    assert!(
        compilation
            .artifacts
            .source
            .contains("TaliaStep_spec_main ==")
    );
    let report =
        trace::check_apalache(&compilation.artifacts, &checked, 5, Duration::from_secs(60))
            .unwrap();
    assert!(
        report
            .jobs
            .iter()
            .filter(|job| job.kind != "temporal")
            .all(|job| job.actual == trace::Actual::BoundedHolds),
        "{report:#?}"
    );

    let path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/constraints/view.tal");
    let source = std::fs::read_to_string(&path).unwrap();
    let checked = check::check(parser::parse(path.to_str().unwrap(), &source).unwrap()).unwrap();
    let compilation = backend::compile_apalache(&checked, "ViewApalache", Some(2)).unwrap();
    assert!(
        compilation
            .artifacts
            .jobs
            .iter()
            .all(|job| !job.config.contains("VIEW "))
    );
    let report =
        trace::check_apalache(&compilation.artifacts, &checked, 2, Duration::from_secs(60))
            .unwrap();
    assert_eq!(
        report.clauses,
        vec!["view counter_view: not applied (bounded search does not merge states)"]
    );

    let path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/constraints/action.tal");
    let source = std::fs::read_to_string(&path).unwrap();
    let checked = check::check(parser::parse(path.to_str().unwrap(), &source).unwrap()).unwrap();
    let compilation =
        backend::compile_apalache(&checked, "ActionConstraintApalache", Some(5)).unwrap();
    assert!(
        compilation
            .artifacts
            .jobs
            .iter()
            .all(|job| !job.config.contains("ACTION_CONSTRAINT "))
    );
    assert!(
        compilation
            .artifacts
            .source
            .contains("talia__action__stopped"),
        "{}",
        compilation.artifacts.source
    );
    let report =
        trace::check_apalache(&compilation.artifacts, &checked, 5, Duration::from_secs(60))
            .unwrap();
    assert_action_fixture_bounded(&report);

    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/constraints/action-holds.tal");
    let source = std::fs::read_to_string(&path).unwrap();
    let checked = check::check(parser::parse(path.to_str().unwrap(), &source).unwrap()).unwrap();
    let compilation = backend::compile_apalache(&checked, "ActionHoldsApalache", Some(5)).unwrap();
    let report =
        trace::check_apalache(&compilation.artifacts, &checked, 5, Duration::from_secs(60))
            .unwrap();
    assert_action_holds_fixture_bounded(&report);
}
