use super::*;

#[test]
fn z3_lasso_search_agrees_with_native_and_apalache_reports_not_supported() {
    if support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "z3_lasso_search_agrees_with_native_and_apalache_reports_not_supported",
    ) {
        return;
    }
    for fixture in &FIXTURES[..2] {
        let (checked, compilation) = checked_file(fixture);
        let jobs = compilation
            .artifacts
            .jobs
            .iter()
            .filter(|job| job.kind == "temporal")
            .cloned()
            .collect::<Vec<_>>();
        let native = explore::check(&compilation.source, &checked, &jobs).jobs;
        let z3 = symbolic::check(
            &compilation.source,
            &checked,
            &jobs,
            8,
            Duration::from_secs(120),
            symbolic::DEFAULT_MEMORY_LIMIT_MB,
            None,
        )
        .jobs;
        assert_eq!(native.len(), z3.len());
        for (native, z3) in native.iter().zip(&z3) {
            let expected = match native.actual {
                Actual::Holds => Actual::BoundedHolds,
                ref actual => actual.clone(),
            };
            assert_eq!(
                z3.actual, expected,
                "{fixture}: {} [{}]: {:?}",
                native.property, native.spec, z3.error
            );
        }
    }
    let (checked, compilation) = checked_file("tests/fixtures/contracts/local_empty_types.tal");
    let z3 = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        3,
        Duration::from_secs(120),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    );
    let tautology = z3
        .jobs
        .iter()
        .find(|job| job.property == "vacuous_future")
        .unwrap();
    assert_eq!(tautology.actual, Actual::Holds);
    assert_eq!(
        tautology.reason.as_deref(),
        Some(talia::trace::TAUTOLOGY_REASON)
    );
    let apalache = run(
        FIXTURES[0],
        &["--engine", "apalache", "--json", "--length", "3"],
    );
    let apalache_text = text(&apalache);
    if support::skip_without(
        "Apalache",
        !apalache_text.contains("Apalache not found"),
        "z3_lasso_search_agrees_with_native_and_apalache_reports_not_supported",
    ) {
        return;
    }
    let report: serde_json::Value = serde_json::from_slice(&apalache.stdout).unwrap();
    for job in report["jobs"].as_array().unwrap() {
        if job["property"] == "<structural>" {
            assert_eq!(job["actual"], "BoundedHolds", "{apalache_text}");
        } else {
            assert_eq!(job["actual"], "NotChecked", "{apalache_text}");
        }
    }
}
