use super::*;

#[test]
fn mapped_refinement_surface_fixtures_run_on_z3_and_apalache_when_available() {
    for fixture in REFINEMENT_SURFACE_FIXTURES {
        let loaded = refinement_fixture(fixture);
        let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
        if !support::skip_without(
            "Z3",
            symbolic::solver::discover().is_ok(),
            "mapped_refinement_surface_fixtures_run_on_z3_and_apalache_when_available",
        ) {
            let mut compilation = backend::compile(&checked, "Model").unwrap();
            compilation
                .artifacts
                .jobs
                .retain(|job| job.kind == "refinement");
            let report = symbolic::check(
                &compilation.source,
                &checked,
                &compilation.artifacts.jobs,
                3,
                Duration::from_secs(30),
                symbolic::DEFAULT_MEMORY_LIMIT_MB,
                None,
            );
            assert_eq!(
                report.jobs[0].actual,
                Actual::BoundedHolds,
                "{fixture}: {report:#?}"
            );
        }
        if !support::skip_without(
            "Apalache",
            trace::discover_apalache().is_ok(),
            "mapped_refinement_surface_fixtures_run_on_z3_and_apalache_when_available",
        ) {
            let mut compilation = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
            compilation
                .artifacts
                .jobs
                .retain(|job| job.kind == "refinement");
            let report = trace::check_apalache(
                &compilation.artifacts,
                &checked,
                3,
                Duration::from_secs(120),
            )
            .unwrap();
            assert_eq!(
                report.jobs[0].actual,
                Actual::BoundedHolds,
                "{fixture}: {report:#?}"
            );
        }
    }
}

#[test]
fn community_libraries_agree_on_apalache() {
    if support::skip_without(
        "Apalache",
        trace::discover_apalache().is_ok(),
        "community_libraries_agree_on_apalache",
    ) {
        return;
    }
    for path in COMMUNITY_LIBRARY_FIXTURES {
        let source = std::fs::read_to_string(path).unwrap();
        let loaded = project(&[(path, &source)], path).unwrap();
        let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
        let mut compilation = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
        compilation
            .artifacts
            .jobs
            .retain(|job| job.property == "library_results");
        assert!(!compilation.artifacts.source.contains("intrinsic_"));
        let report = trace::check_apalache(
            &compilation.artifacts,
            &checked,
            1,
            Duration::from_secs(600),
        )
        .unwrap();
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
fn refinement_fairness_runs_on_z3_and_remains_unsupported_on_apalache() {
    let files = [
        (
            "concrete.tal",
            "use abstract\nstate flag: Bool\ninit { flag = False }\ninst target = abstract() maps {}\nstep { next {} }\nspec main { refines target }\n",
        ),
        (
            "abstract.tal",
            "state flag: Bool\ninit { flag = False }\naction set { require !flag\nnext { flag' = True } }\nstep { set }\nspec behavior { fair set }\n",
        ),
    ];
    let loaded = project(&files, "concrete.tal").unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();

    if !support::skip_without(
        "Z3",
        symbolic::solver::discover().is_ok(),
        "refinement_fairness_runs_on_z3_and_remains_unsupported_on_apalache",
    ) {
        let compilation = backend::compile(&checked, "Model").unwrap();
        let jobs = compilation
            .artifacts
            .jobs
            .iter()
            .filter(|job| job.kind == "refinement_fairness")
            .cloned()
            .collect::<Vec<_>>();
        let report = symbolic::check(
            &compilation.source,
            &checked,
            &jobs,
            1,
            Duration::from_secs(30),
            symbolic::DEFAULT_MEMORY_LIMIT_MB,
            None,
        );
        assert_eq!(report.jobs[0].actual, Actual::Counterexample, "{report:#?}");
        assert!(report.jobs[0].error.is_none(), "{report:#?}");
        assert!(report.jobs[0].trace.is_some(), "{report:#?}");
    }

    if !support::skip_without(
        "Apalache",
        trace::discover_apalache().is_ok(),
        "refinement_fairness_runs_on_z3_and_remains_unsupported_on_apalache",
    ) {
        let mut compilation = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
        compilation
            .artifacts
            .jobs
            .retain(|job| job.kind == "refinement_fairness");
        let report = trace::check_apalache(
            &compilation.artifacts,
            &checked,
            1,
            Duration::from_secs(120),
        )
        .unwrap();
        assert_eq!(report.jobs[0].actual, Actual::NotChecked);
        assert_eq!(
            report.jobs[0].error.as_deref(),
            Some("temporal properties are not checked by the Apalache engine")
        );
    }
}
