use crate::support;
use support::*;
use talia::{ast::Outcome, backend, check, explore, parser, trace};

#[test]
fn direct_and_aliased_traces_emit_identical_semantics() {
    fn without_provenance(source: String) -> String {
        source
            .lines()
            .filter(|line| !line.starts_with("\\* "))
            .collect::<Vec<_>>()
            .join("\n")
    }
    assert_eq!(
        without_provenance(build_fixture("valid/trace-direct").source),
        without_provenance(build_fixture("valid/trace-alias").source),
    );
}

#[test]
fn scenario_expectations_override_spec_and_shared_expectations() {
    let build = build_fixture("valid/expectation-precedence");
    let outcomes: Vec<_> = build
        .jobs
        .iter()
        .filter(|job| job.kind == "temporal")
        .map(|job| (job.scenario.as_str(), job.expected.clone()))
        .collect();
    assert_eq!(
        outcomes,
        vec![
            ("two_workers", Outcome::Holds),
            ("three_workers", Outcome::Counterexample),
            ("five_workers", Outcome::Holds),
        ]
    );
}

#[test]
fn expectation_targets_and_outcomes_are_checked() {
    for (name, message) in [
        ("unknown-expectation-target", "unknown property absent"),
        (
            "duplicate-expectation-target",
            "duplicate spec expectation property",
        ),
        ("wrong-outcome", "incompatible with the property"),
        ("case-insensitive-output", "Main is not snake_case"),
    ] {
        reject_fixture(name, message);
    }
}

#[test]
fn simple_jobs_isolate_properties_and_always_check_structure() {
    let build = compile(simple()).unwrap();
    assert_eq!(build.jobs.len(), 12);
    for job in &build.jobs {
        assert!(job.config.contains("TaliaTypeOK"));
        if job.kind == "temporal" {
            assert_eq!(
                job.config
                    .lines()
                    .filter(|line| line.starts_with("PROPERTY "))
                    .count(),
                1
            );
        }
    }
}

#[test]
fn negative_parameters_use_module_definitions_in_tlc_configs() {
    let build = compile(parse_file(
        "tests/fixtures/contracts/negative_parameter.tal",
    ))
    .unwrap();
    for job in &build.jobs {
        assert!(job.config.contains("CONSTANT v_initial_value <- input_"));
        assert!(!job.config.contains("= -3"));
    }
    assert!(
        build
            .source
            .lines()
            .any(|line| line.starts_with("input_") && line.ends_with(" == (-3)"))
    );
}

#[test]
fn tuple_scenario_values_use_module_definitions_not_cfg_tuple_syntax() {
    let source = r#"
type Box { Box(values: Set((Int, Bool))) }
param direct: (Int, Bool)
param nested_set: Set((Int, Bool))
param nested_record: Box
state ready: Bool
init { ready = True }
step { next {} }
spec main {}
scenario values {
  direct = (1, True)
  nested_set = {(2, False)}
  nested_record = Box(values: {(3, True)})
}
"#;
    let build = compile(parser::parse("tuple-scenario.tal", source).unwrap()).unwrap();
    for job in &build.jobs {
        assert!(!job.config.contains("<<"), "{}", job.config);
        for parameter in ["v_direct", "v_nested_set", "v_nested_record"] {
            assert!(
                job.config
                    .contains(&format!("CONSTANT {parameter} <- input_")),
                "{}",
                job.config
            );
        }
    }
    assert!(build.source.contains("== <<1, TRUE>>"), "{}", build.source);
    assert!(build.source.contains("{<<2, FALSE>>}"), "{}", build.source);
    assert!(build.source.contains("{<<3, TRUE>>}"), "{}", build.source);
}

#[test]
fn fairness_lowers_per_instance_branch_weak_and_strong_forms() {
    let scoped = compile(parse_file("tests/fixtures/contracts/fairness_scope.tal")).unwrap();
    assert!(scoped.source.contains("\\A local_generated_"));
    assert!(scoped.source.contains("WF_vars((action_serve("));
    assert!(
        scoped
            .source
            .contains("action_serve(0) /\\ action_serve_some")
    );
    assert!(scoped.source.contains("WF_vars(action_serve_some)"));
    for job in scoped.jobs.iter().filter(|job| job.kind == "temporal") {
        assert!(
            job.config
                .contains(&format!("SPECIFICATION spec_{}", job.spec))
        );
        assert!(job.config.contains("PROPERTY def_every_instance_runs"));
    }

    let strength = compile(parse_file("tests/fixtures/contracts/strong_fairness.tal")).unwrap();
    assert!(strength.source.contains("WF_vars(action_take)"));
    assert!(strength.source.contains("SF_vars(action_take)"));
}

#[test]
fn clause_specs_lower_subset_fairness_and_always_use_specification() {
    let build = compile(parse_file("tests/fixtures/contracts/spec_clauses.tal")).unwrap();
    assert!(build.source.contains("WF_vars(action_work)"));
    assert!(build.source.contains("WF_<<v_progress>>(action_work)"));
    assert!(
        build
            .jobs
            .iter()
            .all(|job| job.config.starts_with("SPECIFICATION spec_"))
    );
    assert_eq!(
        build
            .jobs
            .iter()
            .filter(|job| job.property == "eventually_progress")
            .count(),
        2
    );
}

#[test]
fn implied_main_and_run_clauses_plan_spec_scenario_pairs() {
    let implied = compile(parse_file("tests/fixtures/contracts/implied_main.tal")).unwrap();
    assert!(implied.jobs.iter().all(|job| job.spec == "main"));

    let checked =
        talia::check::check(parse_file("tests/fixtures/contracts/spec_runs.tal")).unwrap();
    let build = talia::emit::emit(&checked, "Model").unwrap();
    let pairs = build
        .jobs
        .iter()
        .filter(|job| job.kind == "structural")
        .map(|job| (job.spec.as_str(), job.scenario.as_str()))
        .collect::<Vec<_>>();
    assert_eq!(pairs, vec![("first", "one"), ("second", "two")]);
    let warnings = talia::check::warnings(&checked);
    assert_eq!(warnings.len(), 1);
    assert!(warnings[0].message.contains("unused"));
    assert!(warnings[0].help.starts_with("add `run unused`"));
}

#[test]
fn spec_without_run_uses_every_scenario_while_run_limits_one_spec() {
    let build = compile(parse_file(
        "tests/fixtures/contracts/spec_all_scenarios.tal",
    ))
    .unwrap();
    let pairs = build
        .jobs
        .iter()
        .map(|job| (job.spec.as_str(), job.scenario.as_str()))
        .collect::<Vec<_>>();
    assert_eq!(
        pairs,
        vec![("every", "one"), ("every", "two"), ("limited", "one")]
    );
    assert_eq!(
        build
            .jobs
            .iter()
            .map(|job| &job.name)
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        3
    );
}

#[test]
fn clause_spec_errors_are_targeted_and_suggest_names() {
    for (fixture, message) in [
        (
            "fairness-frame-unwritten",
            "fairness on (progress) can never be satisfied: distract never writes progress",
        ),
        ("spec-run-empty", "run must name at least one scenario"),
        ("spec-run-unknown", "did you mean worker?"),
        ("spec-expect-unknown-clause", "did you mean worker_ready?"),
    ] {
        reject_fixture(fixture, message);
    }
}

#[test]
fn deadlock_is_an_accepted_property_expectation() {
    let build = compile(parse_file("tests/fixtures/contracts/deadlock.tal")).unwrap();
    let job = build
        .jobs
        .iter()
        .find(|job| job.property == "valid_phase")
        .unwrap();
    assert_eq!(job.expected, Outcome::Deadlock);
    let structural = build
        .jobs
        .iter()
        .find(|job| job.kind == "structural")
        .unwrap();
    assert_eq!(structural.expected, Outcome::Deadlock);
}

#[test]
fn allow_deadlock_applies_to_every_job_under_only_that_spec() {
    let build = compile(parse_file("tests/fixtures/contracts/allow_deadlock.tal")).unwrap();
    assert!(
        build
            .jobs
            .iter()
            .all(|job| job.config.contains("CHECK_DEADLOCK FALSE"))
    );
    let ordinary = compile(parse_file("tests/fixtures/contracts/deadlock.tal")).unwrap();
    assert!(
        ordinary
            .jobs
            .iter()
            .all(|job| !job.config.contains("CHECK_DEADLOCK"))
    );
    reject_fixture("unknown-allow", "unknown allow value Explosion");
}

#[test]
fn spec_side_expectations_resolve_and_conflicts_are_diagnostics() {
    let build = compile(parse_file("tests/fixtures/contracts/spec_expectations.tal")).unwrap();
    for property in ["ready_holds", "stays_ready"] {
        assert_eq!(
            build
                .jobs
                .iter()
                .find(|job| job.property == property)
                .unwrap()
                .expected,
            Outcome::Holds
        );
    }
    for (fixture, diagnostic) in [
        ("spec-expectation-conflict", "conflicting expectations"),
        ("spec-expectation-unknown", "unknown property"),
        (
            "spec-expectation-wrong-outcome",
            "incompatible with the property kind",
        ),
    ] {
        reject_fixture(fixture, diagnostic);
    }
}

#[test]
fn scenario_sets_booleans_and_enums_use_tlc_literal_encoding() {
    let build = compile(parse_file(
        "tests/fixtures/contracts/scenario_parameters.tal",
    ))
    .unwrap();
    for job in &build.jobs {
        assert!(job.config.contains("CONSTANT v_enabled = TRUE"));
        assert!(
            job.config
                .contains("CONSTANT Mode_PerQuery = Mode_PerQuery")
        );
        assert!(job.config.contains("CONSTANT v_mode = Mode_PerQuery"));
        assert!(
            job.config
                .contains("CONSTANT v_modes = {Mode_PerQuery, Mode_PerSet}")
        );
        assert!(job.config.contains("CONSTANT v_no_ids = {}"));
        assert!(job.config.contains("CONSTANT v_ids <- input_"));
    }
    assert!(build.source.contains("== {(-1), 2}"));
}

#[test]
fn simple_fair_spec_overrides_the_shared_progress_expectation() {
    let mut declarations = parse_file("examples/public/drafts/simple.tal");
    declarations.extend(parse_file("examples/public/drafts/simple-fair.tal"));
    let build = compile(declarations).unwrap();
    assert!(
        build
            .jobs
            .iter()
            .filter(|job| {
                job.property == "everyone_eventually_finishes" && job.spec == "fair_main"
            })
            .all(|job| job.expected == Outcome::Holds)
    );
}

#[test]
fn enabled_only_invariant_is_checked_in_the_initial_state() {
    let source = r#"
state ready: Bool
init { ready = True }
action blocked {
  require ready
  next { ready' = False }
}
step { blocked }
invariant no_progress { !enabled blocked }
spec main {}
"#;
    let checked = check::check(parser::parse("enabled-invariant.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let job = compilation
        .artifacts
        .jobs
        .iter()
        .find(|job| job.property == "no_progress")
        .unwrap();
    assert!(!job.step);
    assert!(
        job.config
            .contains("INVARIANTS TaliaTypeOK def_no_progress")
    );
    assert!(!job.config.contains("PROPERTY def_no_progress"));
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let job = report
        .jobs
        .iter()
        .find(|job| job.property == "no_progress")
        .unwrap();
    assert_eq!(job.actual, trace::Actual::Counterexample, "{report:#?}");
    assert_eq!(job.trace.as_ref().unwrap().steps.len(), 1);
}

#[test]
fn apalache_bounded_specs_omit_quantified_fairness() {
    let source = r#"
state ready: Bool
init { ready = False }
action choose_ready(value: Bool) { next { ready' = value } }
step { choose value in {True, False} { choose_ready(value) } }
invariant typed { ready || !ready }
spec main { strong fair choose_ready }
"#;
    let checked = check::check(parser::parse("quantified-fairness.tal", source).unwrap()).unwrap();
    let tlc = backend::compile(&checked, "Model").unwrap();
    let apalache = backend::compile_apalache(&checked, "Model", Some(2)).unwrap();
    assert!(tlc.artifacts.source.contains("SF_"));
    assert!(!apalache.artifacts.source.contains("SF_"));
    assert!(!apalache.artifacts.source.contains("WF_"));
}
