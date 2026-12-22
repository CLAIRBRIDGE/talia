use crate::support;

use std::time::Duration;
use talia::{backend, certification, check, explore, parser, symbolic, trace, trace::Actual};

fn compile(source: &str) -> (check::Checked, backend::Compilation) {
    let checked = check::check(parser::parse("asserts.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

#[test]
fn echo_shaped_asserts_are_independent_counterexample_jobs() {
    let declarations = support::parse_file("tests/fixtures/contracts/asserts.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);

    for (name, action) in [("first_message_is_m", "n1"), ("parent_is_neighbor", "n2")] {
        let job = report.jobs.iter().find(|job| job.property == name).unwrap();
        assert_eq!(job.kind, "assert");
        assert_eq!(job.actual, Actual::Counterexample, "{job:#?}");
        assert!(job.matched);
        let trace = job.trace.as_ref().unwrap();
        assert_eq!(trace.steps.last().unwrap().action.name, action);
        assert!(
            trace
                .steps
                .iter()
                .flat_map(|step| &step.changes)
                .all(|change| !change.path.contains("__"))
        );
    }
    let json = report.json();
    assert!(json.contains("\"kind\":\"assert\""), "{json}");
    assert!(!json.contains("talia__assert__flag"), "{json}");

    let selected = talia::plan::select_jobs(
        &checked,
        &compilation.artifacts.jobs,
        &talia::plan::SelectionRequest {
            scenario: vec![],
            property: vec!["parent_is_neighbor".into()],
        },
    )
    .unwrap();
    assert_eq!(selected.selected.len(), 1);
    assert_eq!(selected.selected[0].kind, "assert");
}

#[test]
fn assertions_read_parameters_lets_and_choose_bindings_without_guarding_the_step() {
    let source = "param expected: Int\nstate value: Int\ninit { value = 0 }\naction assign(next_value: Int) {\n  when next_value == 1 {\n    choose chosen in {next_value} {\n      let wanted = expected\n      assert matches { chosen == wanted }\n      next { value' = chosen }\n    }\n  } else {\n    next {}\n  }\n}\nstep { assign(1) }\nscenario sample { expected = 2 }\nspec main {\n  run sample\n  expect Counterexample for matches\n}\n";
    let (checked, compilation) = compile(source);
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let assertion = report
        .jobs
        .iter()
        .find(|job| job.property == "matches")
        .unwrap();
    assert_eq!(assertion.actual, Actual::Counterexample);
    assert_eq!(assertion.trace.as_ref().unwrap().steps.len(), 2);
    assert_eq!(
        assertion.trace.as_ref().unwrap().steps[1].action.name,
        "assign"
    );

    let graph = explore::state_graph(
        &compilation.source,
        &checked,
        "sample",
        &compilation.artifacts.jobs,
        8,
    )
    .unwrap();
    assert!(graph.nodes.iter().any(|state| {
        state
            .values
            .iter()
            .any(|(name, value)| name == "value" && value == "1")
    }));

    let holding = source.replace("expected = 2", "expected = 1").replace(
        "expect Counterexample for matches",
        "expect Holds for matches",
    );
    let (checked, compilation) = compile(&holding);
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let assertion = report
        .jobs
        .iter()
        .find(|job| job.property == "matches")
        .unwrap();
    let structural = report
        .jobs
        .iter()
        .find(|job| job.kind == "structural")
        .unwrap();
    assert_eq!(assertion.actual, Actual::Holds);
    assert_eq!(assertion.states, structural.states);

    let default_source = source.replace("  expect Counterexample for matches\n", "");
    let (_, compilation) = compile(&default_source);
    let assertion = compilation
        .artifacts
        .jobs
        .iter()
        .find(|job| job.property == "matches")
        .unwrap();
    assert_eq!(assertion.expected, talia::ast::Outcome::Holds);
}

#[test]
fn lowering_uses_job_selected_hidden_flags_and_hides_them_from_authored_names() {
    let declarations = support::parse_file("tests/fixtures/contracts/asserts.tal");
    let checked = check::check(declarations).unwrap();
    let ordinary = backend::compile(&checked, "Model").unwrap();
    let source = &ordinary.artifacts.source;
    assert!(source.contains("talia__assert__selected"), "{source}");
    assert!(source.contains("talia__assert__flag_1"), "{source}");
    assert!(source.contains("talia__assert__invariant_1"), "{source}");
    assert!(source.contains("talia__assert__selected = 1"), "{source}");
    assert!(source.contains("v_phase' = v_phase"), "{source}");

    let assertion = ordinary
        .artifacts
        .jobs
        .iter()
        .find(|job| job.property == "first_message_is_m")
        .unwrap();
    assert_eq!(assertion.kind, "assert");
    assert_eq!(assertion.expected, talia::ast::Outcome::Counterexample);
    assert!(assertion.config.contains("talia__assert__selected = 1"));
    assert!(
        assertion
            .config
            .contains("INVARIANTS TaliaTypeOK talia__assert__invariant_1")
    );

    let apalache = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    assert!(
        apalache
            .artifacts
            .source
            .contains("talia__assert__invariant_2")
    );
}

#[test]
fn duplicate_non_boolean_and_outside_action_asserts_are_rejected() {
    let duplicate = "state x: Int\ninit { x = 0 }\naction a { assert same { True }\nnext {} }\naction b { assert same { True }\nnext {} }\nstep { choose { a\nb } }\n";
    let error = match check::check(parser::parse("duplicate.tal", duplicate).unwrap()) {
        Ok(_) => panic!("duplicate assertion unexpectedly checked"),
        Err(error) => error,
    };
    assert_eq!(error.message, "duplicate property name same");

    let non_boolean =
        "state x: Int\ninit { x = 0 }\naction a { assert bad { x + 1 }\nnext {} }\nstep { a }\n";
    let error = match check::check(parser::parse("non-boolean.tal", non_boolean).unwrap()) {
        Ok(_) => panic!("non-Boolean assertion unexpectedly checked"),
        Err(error) => error,
    };
    assert_eq!(error.message, "incompatible types: Bool and Int");

    for source in [
        "state x: Int\ninit { assert bad { True } }\nstep { next {} }\n",
        "state x: Int\nfn f() -> Bool { assert bad { True } }\ninit { x = 0 }\nstep { next {} }\n",
        "state x: Int\ninit { x = 0 }\nstep { next {} }\ninvariant p { assert bad { True } }\n",
    ] {
        assert!(parser::parse("outside.tal", source).is_err(), "{source}");
    }
}

#[test]
fn certification_rejects_assert_at_its_span() {
    let source =
        "state x: Int\ninit { x = 0 }\naction a { assert safe { x == 0 }\nnext {} }\nstep { a }\n";
    let declarations = parser::parse("certify-assert.tal", source).unwrap();
    let issue = certification::coverage(&declarations)
        .into_iter()
        .find(|issue| issue.construct == "assert statement")
        .unwrap();
    assert_eq!(issue.span.file, "certify-assert.tal");
    assert_eq!(issue.span.line, 3);
}

mod tool_apalache;
mod tool_tlc;
mod tool_z3;
