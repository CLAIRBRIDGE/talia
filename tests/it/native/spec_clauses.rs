use crate::support;

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;
use std::time::Duration;
use talia::{backend, check, explore, modules, parser, symbolic, trace};

fn compile_fixture(name: &str) -> (check::Checked, backend::Compilation) {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join(format!("tests/fixtures/constraints/{name}.tal"));
    let source = std::fs::read_to_string(&path).unwrap();
    let declarations = parser::parse(path.to_str().unwrap(), &source).unwrap();
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "ConstraintTest").unwrap();
    (checked, compilation)
}

fn native(name: &str) -> talia::trace::Report {
    let (checked, compilation) = compile_fixture(name);
    explore::check(&compilation.source, &checked, &compilation.artifacts.jobs)
}

fn compile_instance_clauses() -> (check::Checked, backend::Compilation) {
    let provider = modules::FileMapProvider::new(BTreeMap::from([
        (
            "counter.tal".to_string(),
            include_str!("../../fixtures/constraints/instance-clauses/counter.tal").to_string(),
        ),
        (
            "model.tal".to_string(),
            include_str!("../../fixtures/constraints/instance-clauses/model.tal").to_string(),
        ),
    ]))
    .unwrap();
    let project = modules::load(&provider, "model.tal").unwrap();
    let checked = check::check_with_names(project.declarations, project.names).unwrap();
    let compilation = backend::compile(&checked, "InstanceClausesTest").unwrap();
    (checked, compilation)
}

#[test]
fn native_constraint_checks_but_does_not_expand_or_count_the_stopped_state() {
    let report = native("state");
    assert!(report.jobs.iter().all(|job| job.matched), "{report:#?}");
    assert!(report.jobs.iter().all(|job| job.states == Some(3)));
    assert_eq!(
        report.clauses,
        vec!["constraint counters_bounded: 1 states not expanded"]
    );
}

#[test]
fn native_prints_zero_for_a_constraint_that_never_stops_a_state() {
    let report = native("zero");
    assert_eq!(
        report.clauses,
        vec!["constraint always_ready: 0 states not expanded"]
    );
}

#[test]
fn every_failed_constraint_counts_and_a_failed_start_is_still_checked() {
    let report = native("several-start");
    assert_eq!(
        report.clauses,
        vec![
            "constraint below_one: 1 states not expanded",
            "constraint below_two: 1 states not expanded",
        ]
    );
    assert_eq!(report.jobs[0].states, Some(0));
    let property = report
        .jobs
        .iter()
        .find(|job| job.property == "start_is_checked")
        .unwrap();
    assert_eq!(property.actual, talia::trace::Actual::Counterexample);
}

fn job<'a>(report: &'a trace::Report, property: &str) -> &'a trace::JobReport {
    report
        .jobs
        .iter()
        .find(|job| job.property == property)
        .unwrap_or_else(|| panic!("no job for {property}: {report:#?}"))
}

#[test]
fn a_step_failing_the_action_constraint_is_taken_and_its_state_checked_but_not_expanded() {
    let report = native("action");
    assert!(report.jobs.iter().all(|job| job.matched), "{report:#?}");
    assert!(report.jobs.iter().all(|job| job.states == Some(3)));
    let violation = job(&report, "at_most_two");
    assert_eq!(violation.actual, trace::Actual::Counterexample);
    assert_eq!(violation.trace.as_ref().unwrap().steps.len(), 4);

    let report = native("action-holds");
    assert!(report.jobs.iter().all(|job| job.matched), "{report:#?}");
    assert!(report.jobs.iter().all(|job| job.states == Some(3)));
    assert_eq!(job(&report, "never_four").actual, trace::Actual::Holds);
    let witness = job(&report, "three_is_checked");
    assert_eq!(witness.actual, trace::Actual::Witness);
    assert_eq!(witness.trace.as_ref().unwrap().steps.len(), 4);
    assert!(
        report
            .jobs
            .iter()
            .all(|job| job.actual != trace::Actual::Deadlock)
    );
}

#[test]
fn native_simulation_checks_the_state_a_failing_step_reaches_then_ends_the_behavior() {
    let simulate = |name: &str| {
        let (checked, compilation) = compile_fixture(name);
        explore::check_with_options(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            &explore::Options {
                simulation: Some(explore::SimulationOptions {
                    behaviors: 3,
                    depth: 10,
                    seed: 5,
                }),
                ..Default::default()
            },
            true,
        )
    };
    let report = simulate("action");
    let violation = job(&report, "at_most_two");
    assert_eq!(
        violation.actual,
        trace::Actual::Counterexample,
        "{report:#?}"
    );
    assert_eq!(violation.trace.as_ref().unwrap().steps.len(), 4);
    let report = simulate("action-holds");
    assert_eq!(
        job(&report, "never_four").actual,
        trace::Actual::NotViolatedInSimulation,
        "{report:#?}"
    );
}

#[test]
fn tuple_view_merges_states_and_tlc_cfg_names_generated_operators() {
    let (checked, compilation) = compile_fixture("view");
    assert!(
        compilation
            .artifacts
            .jobs
            .iter()
            .all(|job| job.config.contains("VIEW TaliaView_spec_main"))
    );
    assert!(
        compilation
            .artifacts
            .source
            .contains("TaliaView_spec_main ==")
    );
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(report.jobs.iter().all(|job| job.states == Some(3)));

    let (_, constrained) = compile_fixture("state");
    assert!(
        constrained
            .artifacts
            .jobs
            .iter()
            .all(|job| job.config.contains("CONSTRAINT TaliaConstraint_spec_main"))
    );
    let (_, action) = compile_fixture("action");
    assert!(action.artifacts.jobs.iter().all(|job| {
        job.config
            .contains("ACTION_CONSTRAINT TaliaActionConstraint_spec_main")
    }));
    assert!(!action.artifacts.source.contains("talia__action__stopped"));
}

#[test]
fn constraint_is_applied_before_view_identity() {
    let report = native("combined");
    assert!(report.jobs.iter().all(|job| job.matched), "{report:#?}");
    assert!(report.jobs.iter().all(|job| job.states == Some(1)));
    assert_eq!(
        report.clauses,
        vec!["constraint below_one: 1 states not expanded"]
    );
}

#[test]
fn every_expect_target_in_a_check_list_compiles() {
    let (_, compilation) = compile_fixture("check");
    let properties = compilation
        .artifacts
        .jobs
        .iter()
        .map(|job| job.property.as_str())
        .collect::<Vec<_>>();
    assert_eq!(
        properties,
        vec!["<structural>", "selected", "also_selected"]
    );
}

#[test]
fn expect_target_omitted_by_check_is_a_located_error() {
    let source = "state ready: Bool\ninit { ready = True }\nstep { next {} }\ninvariant selected { ready }\ninvariant omitted { !ready }\nspec main {\n  check selected\n  expect Holds for omitted\n}\n";
    let declarations = parser::parse("unchecked-expect.tal", source).unwrap();
    let error = match check::check(declarations) {
        Ok(_) => panic!("unchecked expectation unexpectedly compiled"),
        Err(error) => error,
    };
    assert_eq!(
        error.message,
        "expect for omitted has no effect: spec main does not check omitted"
    );
    assert_eq!(error.span.file, "unchecked-expect.tal");
    assert_eq!(error.span.line, 8);
    assert_eq!(error.span.column, 20);
    assert_eq!(&source[error.span.start..error.span.end], "omitted");
}

#[test]
fn unchecked_dotted_expect_target_is_reported_as_authored() {
    let provider = modules::FileMapProvider::new(BTreeMap::from([
        (
            "counter.tal".to_string(),
            include_str!("../../fixtures/constraints/instance-clauses/counter.tal").to_string(),
        ),
        (
            "model.tal".to_string(),
            "use counter\n\ninst c = counter()\n\nstep { c.inc }\n\ninvariant local { True }\n\nspec main {\n  check local\n  expect Holds for c.nonneg\n}\n"
                .to_string(),
        ),
    ]))
    .unwrap();
    let project = modules::load(&provider, "model.tal").unwrap();
    let error = match check::check_with_names(project.declarations, project.names) {
        Ok(_) => panic!("unchecked dotted expectation unexpectedly compiled"),
        Err(error) => error,
    };
    assert_eq!(
        error.message,
        "expect for c.nonneg has no effect: spec model.main does not check c.nonneg"
    );
    assert_eq!(error.span.file, "model.tal");
    assert_eq!(error.span.line, 11);
    assert_eq!(error.span.column, 20);
}

#[test]
fn native_spec_clauses_resolve_instance_properties_and_derived_values() {
    let (checked, compilation) = compile_instance_clauses();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert!(report.jobs.iter().all(|job| job.matched), "{report:#?}");
    assert!(
        report
            .jobs
            .iter()
            .filter(|job| job.property != "<structural>")
            .all(|job| report.names.display(&job.property) == "c.nonneg"),
        "{report:#?}"
    );
    assert!(report.jobs.iter().all(|job| job.states == Some(3)));
    assert_eq!(
        report.clauses,
        vec!["constraint c.bounded: 1 states not expanded"]
    );
}

#[test]
fn cli_property_cannot_reenable_a_property_omitted_by_check() {
    let path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/constraints/check.tal");
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", path.to_str().unwrap(), "--property", "omitted"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("selection matched zero jobs"), "{stderr}");
}

#[test]
fn contextual_clause_words_remain_ordinary_names_elsewhere() {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/constraints/contextual-names.tal");
    let source = std::fs::read_to_string(&path).unwrap();
    let declarations = parser::parse(path.to_str().unwrap(), &source).unwrap();
    check::check(declarations).unwrap();
}

fn error(source: &str) -> String {
    let declarations = parser::parse("clause-error.tal", source).unwrap();
    match check::check(declarations) {
        Ok(_) => panic!("expected clause error"),
        Err(error) => error.to_string(),
    }
}

#[test]
fn a_view_naming_a_constant_is_a_located_error() {
    let source = "const base = 2\nstate count: Int\ninit { count = 0 }\nderived fixed = base + 1\nderived count_view = count\nstep { next {} }\ninvariant safe { count >= 0 }\nspec main {\n  view fixed\n}\nspec other {\n  view count_view\n}\n";
    let declarations = parser::parse("constant-view.tal", source).unwrap();
    let error = match check::check(declarations) {
        Ok(_) => panic!("a constant view unexpectedly compiled"),
        Err(error) => error,
    };
    assert_eq!(
        error.message,
        "view fixed cannot be a constant: a view must read the state, or every state counts as the same state and only the start states are explored"
    );
    assert_eq!(error.span.file, "constant-view.tal");
    assert_eq!(error.span.line, 9);
    assert_eq!(error.span.column, 8);
    assert_eq!(&source[error.span.start..error.span.end], "fixed");
}

#[test]
fn check_and_view_errors_are_located_and_explain_the_rule() {
    let unknown = error(
        "state ready: Bool\ninit { ready = True }\nstep { next {} }\ninvariant known { ready }\nspec main { check knwon }\n",
    );
    assert!(unknown.contains("unknown property knwon"), "{unknown}");
    assert!(unknown.contains("did you mean known?"), "{unknown}");

    let mixed = error(
        "type Node { A\nB }\nconst nodes = {A, B}\nstate owner: Node\ninit { owner = A }\nderived owner_view = owner\nstep { next {} }\ninvariant safe { owner in nodes }\nspec main { view owner_view\nsymmetric nodes }\n",
    );
    assert!(mixed.contains("view and symmetric cannot be used in one spec: with both, the result depends on the order in which states are found"), "{mixed}");

    let asymmetric = error(
        "type Node { A\nB }\nconst nodes = {A, B}\nstate owner: Node\ninit { owner = A }\nderived only_a = owner == A\nstep { next {} }\ninvariant safe { owner in nodes }\nspec main { constraint only_a\nsymmetric nodes }\n",
    );
    assert!(
        asymmetric.contains("symmetric nodes: A is named here"),
        "{asymmetric}"
    );
}

fn assert_action_fixture_bounded(report: &trace::Report) {
    assert_eq!(
        job(report, "<structural>").actual,
        trace::Actual::BoundedHolds,
        "{report:#?}"
    );
    let violation = job(report, "at_most_two");
    assert_eq!(
        violation.actual,
        trace::Actual::Counterexample,
        "{report:#?}"
    );
    assert_eq!(
        violation.trace.as_ref().unwrap().steps.len(),
        4,
        "{report:#?}"
    );
}

fn assert_action_holds_fixture_bounded(report: &trace::Report) {
    assert_eq!(
        job(report, "never_four").actual,
        trace::Actual::BoundedHolds,
        "{report:#?}"
    );
    assert_eq!(
        job(report, "<structural>").actual,
        trace::Actual::BoundedHolds,
        "{report:#?}"
    );
    let witness = job(report, "three_is_checked");
    assert_eq!(witness.actual, trace::Actual::Witness, "{report:#?}");
    assert_eq!(
        witness.trace.as_ref().unwrap().steps.len(),
        4,
        "{report:#?}"
    );
}

mod tool_apalache;
mod tool_tlc;
mod tool_z3;
