use super::*;

#[test]
fn community_libraries_agree_on_z3() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "community_libraries_agree_on_z3",
    ) {
        return;
    }
    for path in COMMUNITY_LIBRARY_FIXTURES {
        let (checked, mut compilation) = fold_fixture(path);
        compilation
            .artifacts
            .jobs
            .retain(|job| job.property == "library_results");
        let report = symbolic::check(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            1,
            Duration::from_secs(60),
            symbolic::DEFAULT_MEMORY_LIMIT_MB,
            None,
        );
        assert!(
            report
                .jobs
                .iter()
                .all(|job| job.actual == Actual::BoundedHolds),
            "{path}: {report:#?}"
        );
    }
}

#[test]
fn fold_fixture_passes_on_z3() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "fold_fixture_passes_on_z3",
    ) {
        return;
    }
    let (checked, compilation) = fold_fixture("tests/fixtures/folds/engine-agreement.tal");
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        1,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual == Actual::BoundedHolds),
        "{report:#?}"
    );
}

#[test]
fn mapped_primes_and_ordinary_requires_callbacks_agree_on_z3() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "mapped_primes_and_ordinary_requires_callbacks_agree_on_z3",
    ) {
        return;
    }
    for name in ["c28-scalar", "c28", "c28-mapped-parenthesized"] {
        let (checked, compilation) = verdict_fixture(name);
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
            report
                .jobs
                .iter()
                .find(|job| job.property == "abstract_step")
                .unwrap()
                .actual,
            Actual::Counterexample,
            "{name}: {report:#?}"
        );
    }
    for (name, function) in [
        ("requires-callback", "positive"),
        ("requires-accumulator", "combine"),
    ] {
        let (checked, compilation) = verdict_fixture(name);
        let report = symbolic::check(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            2,
            Duration::from_secs(60),
            symbolic::DEFAULT_MEMORY_LIMIT_MB,
            None,
        );
        assert!(!report.jobs.is_empty());
        assert!(
            report.jobs.iter().all(|job| job.actual == Actual::ToolError
                && job.error.as_deref().is_some_and(
                    |error| error.contains(&format!("call to '{function}' violates requires"))
                )),
            "{report:#?}"
        );
    }
}
