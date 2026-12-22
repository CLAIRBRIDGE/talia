use super::*;

fn model(failing: bool, scenarios: bool) -> (Checked, Build) {
    let parameter = if scenarios {
        "param limit: Int\n"
    } else {
        "const limit = 2\n"
    };
    let source = format!(
        "{parameter}\
state x: Int
init {{ x = 0 }}
step {{ next {{ x' = (x + 1) % (limit + 1) }} }}
invariant first {{ x >= 0 }}
invariant second {{ x {} limit }}
invariant third {{ x <= limit }}
spec main {{}}
{}",
        if failing { "<" } else { "<=" },
        if scenarios {
            "scenario small { limit = 2 }\nscenario large { limit = 3 }"
        } else {
            ""
        }
    );
    let checked = check::check(parser::parse("sharing.tal", &source).unwrap()).unwrap();
    let build = backend::emit(&checked, "Model").unwrap();
    (checked, build)
}

fn budget() -> JvmBudget {
    JvmBudget {
        total_mb: 512,
        heap_mb: 384,
        direct_mb: 128,
    }
}

fn verify(failing: bool, scenarios: bool, processes: usize) {
    let (java, jar) = require_tlc("shared TLC verify");
    let (checked, build) = model(failing, scenarios);
    let directory = TempDir::new().unwrap();
    let results = shared_tlc::run(
        &java,
        &jar,
        &build,
        &directory.0,
        Duration::from_secs(30),
        budget(),
        TlcExecutionOptions::default(),
        &|_| false,
    )
    .unwrap();
    assert_eq!(
        fs::read_dir(&directory.0)
            .unwrap()
            .filter_map(Result::ok)
            .filter(|entry| entry.path().extension().is_some_and(|ext| ext == "cfg"))
            .count(),
        processes
    );
    let decoder = Decoder::new(&build, &checked);
    for (job, result) in build.jobs.iter().zip(results) {
        let result = result.unwrap();
        let single_dir = TempDir::new().unwrap();
        let single = run_tlc_job(
            &java,
            &jar,
            &build,
            job,
            &single_dir.0,
            Duration::from_secs(30),
            budget(),
            TlcExecutionOptions::default(),
        )
        .unwrap();
        let actual = classify(result.returncode, result.timed_out, &result.output, job);
        assert_eq!(
            actual,
            classify(single.returncode, single.timed_out, &single.output, job)
        );
        assert_ne!(actual.0, Actual::ToolError, "{}", result.output);
        assert_eq!(
            distinct_states(&result.output),
            distinct_states(&single.output)
        );
        if matches!(actual.0, Actual::Counterexample | Actual::Witness) {
            assert_eq!(
                parse_trace(&result.output, &decoder),
                parse_trace(&single.output, &decoder)
            );
        }
    }
}

#[cfg(unix)]
#[test]
fn shared_tlc_timeout_is_shared_by_unresolved_jobs() {
    let (_, build) = model(false, false);
    let directory = TempDir::new().unwrap();
    let launcher = directory.0.join("timeout.sh");
    let operator = &build
        .jobs
        .iter()
        .find(|job| job.property == "second")
        .unwrap()
        .checked_operator;
    executable_script(
        &launcher,
        &format!(
            "#!/bin/sh\nprintf '%s\\n' '@!@!@STARTMSG 2110:1 @!@!@' 'Invariant {operator} is violated.' '@!@!@ENDMSG 2110 @!@!@'\nsleep 10\n"
        ),
    );
    let results = shared_tlc::run(
        &launcher.to_string_lossy(),
        Path::new("unused.jar"),
        &build,
        &directory.0,
        Duration::from_millis(50),
        budget(),
        TlcExecutionOptions::default(),
        &|_| false,
    )
    .unwrap();
    for (job, result) in build.jobs.iter().zip(results) {
        let result = result.unwrap();
        assert_eq!(
            classify(result.returncode, result.timed_out, &result.output, job).0,
            Actual::Timeout
        );
    }
    assert_eq!(
        fs::read_dir(&directory.0)
            .unwrap()
            .filter_map(Result::ok)
            .filter(|entry| entry.path().extension().is_some_and(|ext| ext == "cfg"))
            .count(),
        1
    );
}

fn verify_apalache(failing: bool, processes: usize) {
    let binary =
        crate::test_tools::require_tool("Apalache", discover_apalache(), "shared Apalache verify");
    let (model, _) = model(failing, false);
    let compilation = backend::compile_apalache(&model, "Model", Some(3)).unwrap();
    let build = &compilation.artifacts;
    let directory = TempDir::new().unwrap();
    let memory = JvmBudget {
        total_mb: 4096,
        heap_mb: 2048,
        direct_mb: 2048,
    };
    let runs = shared_apalache::run(
        &binary,
        build,
        &directory.0,
        3,
        Duration::from_secs(60),
        memory,
    )
    .unwrap();
    assert_eq!(fs::read_dir(&directory.0).unwrap().count(), processes);
    for (job, result) in build.jobs.iter().zip(runs) {
        let run = result.unwrap().unwrap();
        let mut classifier = job.clone();
        classifier.config = run.config.clone();
        let (actual, error) = classify_apalache(&run.result, &classifier, &build.runtime_checks);
        assert_eq!(
            actual,
            if failing && job.property == "second" {
                Actual::Counterexample
            } else {
                Actual::BoundedHolds
            },
            "{}: {:?}\n{}",
            job.property,
            error,
            run.result.output
        );
    }
}

mod tool_tlc {
    use super::*;

    #[test]
    fn shared_tlc_three_holding_invariants_one_process() {
        verify(false, false, 1);
    }

    #[test]
    fn shared_tlc_second_fails_retries_only_pending_and_keeps_trace() {
        verify(true, false, 2);
    }

    #[test]
    fn shared_tlc_different_constants_separate_processes() {
        verify(false, true, 2);
    }

    #[test]
    fn shared_tlc_located_runtime_error_ends_scenario() {
        require_tlc("shared_tlc_located_runtime_error_ends_scenario");
        let path = "tests/fixtures/enabled/empty-choice.tal";
        let (checked, _) = contract(path);
        let compilation = backend::compile(&checked, "Model").unwrap();
        let report = super::super::super::check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            Duration::from_secs(30),
            false,
        )
        .unwrap();
        assert!(report.jobs.len() >= 2);
        assert!(
            report
                .jobs
                .iter()
                .all(|job| job.actual == Actual::ToolError)
        );
        assert!(report.jobs.iter().all(|job| {
            job.error
                .as_ref()
                .is_some_and(|error| error.contains("Talia") && error.contains("empty"))
        }));
    }

    #[test]
    fn shared_tlc_holding_temporal_properties_keep_tautology_metadata() {
        require_tlc("shared_tlc_holding_temporal_properties_keep_tautology_metadata");
        let source = "state x: Int\ninit { x = 0 }\nstep { next { x' = 1 - x } }\n\
temporal eventual { eventually { x >= 0 } }\n\
temporal vacuous { all id in set.empty() { eventually { x == id } } }\n\
spec main {}\n";
        let model = check::check(parser::parse("temporal-sharing.tal", source).unwrap()).unwrap();
        let mut compilation = backend::compile(&model, "Model").unwrap();
        let shared = super::super::super::check(
            &compilation.artifacts,
            &compilation.source,
            &model,
            Duration::from_secs(30),
            false,
        )
        .unwrap();
        let jobs = std::mem::take(&mut compilation.artifacts.jobs);
        for (job, report) in jobs.into_iter().zip(&shared.jobs) {
            compilation.artifacts.jobs = vec![job];
            let single = super::super::super::check(
                &compilation.artifacts,
                &compilation.source,
                &model,
                Duration::from_secs(30),
                false,
            )
            .unwrap();
            assert_eq!(report.actual, single.jobs[0].actual);
            assert_eq!(report.reason, single.jobs[0].reason);
            assert_eq!(report.states, single.jobs[0].states);
            assert_eq!(report.trace, single.jobs[0].trace);
        }
    }

    #[test]
    fn shared_tlc_runtime_error_keeps_an_earlier_witness() {
        require_tlc("shared_tlc_runtime_error_keeps_an_earlier_witness");
        let source = "state x: Int\ninit { x = 0 }\nstep { next { x' = 1 - x } }\n\
reach initial { x == 0 }\n\
invariant partial { x == 0 || map.from_keys(set.empty(), fn(k) { False })[x] }\n\
spec main {}\n";
        let model = check::check(parser::parse("runtime-sharing.tal", source).unwrap()).unwrap();
        let compilation = backend::compile(&model, "Model").unwrap();
        let shared = super::super::super::check(
            &compilation.artifacts,
            &compilation.source,
            &model,
            Duration::from_secs(30),
            false,
        )
        .unwrap();
        assert_eq!(shared.jobs.len(), 3, "{}", shared.human());
        for job in &shared.jobs {
            if job.kind == "reach" {
                assert_eq!(job.actual, Actual::Witness, "{}", shared.human());
                assert!(job.matched, "{}", shared.human());
                let trace = job.trace.as_ref().expect("the witness has a trace");
                assert_eq!(trace.steps.len(), 1, "{}", shared.human());
            } else {
                assert_eq!(job.actual, Actual::ToolError, "{}", shared.human());
                assert!(!job.matched, "{}", shared.human());
                assert!(job.trace.is_none(), "{}", shared.human());
            }
        }
        let errors = shared
            .jobs
            .iter()
            .filter_map(|job| job.error.as_deref())
            .filter(|error| error.contains("map lookup key is absent"))
            .count();
        assert!(errors >= 1, "{}", shared.human());
    }
}

mod tool_apalache {
    use super::*;

    #[test]
    fn shared_apalache_three_holding_invariants_one_process() {
        verify_apalache(false, 1);
    }

    #[test]
    fn shared_apalache_second_fails_retries_only_pending() {
        verify_apalache(true, 2);
    }
}
