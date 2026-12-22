use crate::support;

use std::time::Duration;
use talia::{backend, check, explore, parser, symbolic, trace::Actual};

fn checked(source: &str) -> check::Checked {
    check::check(parser::parse("step-invariant.tal", source).unwrap()).unwrap()
}

fn diagnostic(source: &str) -> String {
    match check::check(parser::parse("step-invariant.tal", source).unwrap()) {
        Ok(_) => panic!("source unexpectedly checked"),
        Err(error) => error.message,
    }
}

fn model_with(property: &str) -> String {
    format!(
        "state x: 0..2\ninit {{ x = 0 }}\naction seek {{ next {{ x' = 1 }} }}\nstep {{ seek }}\n{property}\nspec main {{}}\n"
    )
}

#[test]
fn step_invariant_diagnostics_are_exact() {
    assert_eq!(
        diagnostic(&model_with("reach r { x' > x }")),
        "reach checks states, not steps; a property about a step is an invariant: invariant r { x' > x }"
    );
    assert_eq!(
        diagnostic(&model_with("temporal t { eventually { x' > x } }")),
        talia::check::TEMPORAL_STEP_PLACEMENT
    );
    assert_eq!(
        diagnostic(
            "param limit: Int\nstate x: Int\ninit { x = 0 }\nstep { next {} }\ninvariant i { limit' == limit }\n"
        ),
        "limit is a parameter; it has no value after the step"
    );
    assert_eq!(
        diagnostic(
            "const limit = 1\nstate x: Int\ninit { x = 0 }\nstep { next {} }\ninvariant i { limit' == limit }\n"
        ),
        "limit is a constant; it has no value after the step"
    );
    assert_eq!(
        diagnostic(&model_with("invariant i { x'' == x }")),
        "x'' has two primes; a property reads one step, so write x'"
    );
    assert_eq!(
        diagnostic(
            "state x: Int\nfn name(value: Int) -> Int { value + x' }\ninit { x = 0 }\nstep { next {} }\n"
        ),
        "a fn cannot read the state after the step; prime the call instead: name(value)'"
    );
    assert_eq!(
        diagnostic(
            "state x: Int\nfn count() -> Int { x }\ninit { x = 0 }\nstep { next {} }\ninvariant i { count()' >= count() }\n"
        ),
        "count() has no arguments, so it is not primed; declare derived count = ... and write count'"
    );
    assert_eq!(
        diagnostic("state x: Int\ninit { x = 0 }\nstep { next { x' = (x + 1)' } }\n"),
        "a prime may follow a call or parenthesized expression only in a property; next reads the pre-state, so name the value with let"
    );
}

#[test]
fn actions_are_exact_step_predicates_only_in_step_invariants() {
    let source = "state value: 0..2\ninit { value = 0 }\naction one { next { value' = 1 } }\naction two { next { value' = 2 } }\nstep { choose { one\ntwo } }\ninvariant labelled { value' == 2 => one }\nspec main { expect Counterexample for labelled }\n";
    let model = checked(source);
    let compilation = backend::compile(&model, "Model").unwrap();
    assert!(compilation.artifacts.source.contains("one"));
    let report = explore::check(&compilation.source, &model, &compilation.artifacts.jobs);
    assert_eq!(
        report
            .jobs
            .iter()
            .find(|job| job.property == "labelled")
            .unwrap()
            .actual,
        Actual::Counterexample
    );

    assert_eq!(
        diagnostic(
            "state x: Int\ninit { x = 0 }\naction one { next { x' = 1 } }\nstep { one }\nderived bad = one\n"
        ),
        "actions cannot be used as values; use the action in step, or test it in a step invariant"
    );

    let chosen = checked(
        "state value: 0..2\ninit { value = 0 }\naction pick { choose next_value in {1, 2} { next { value' = next_value } } }\nstep { pick }\ninvariant exact_choice { pick }\nspec main {}\n",
    );
    let compilation = backend::compile(&chosen, "Model").unwrap();
    let report = explore::check(&compilation.source, &chosen, &compilation.artifacts.jobs);
    assert_eq!(
        report
            .jobs
            .iter()
            .find(|job| job.property == "exact_choice")
            .unwrap()
            .actual,
        Actual::Holds
    );
}

#[test]
fn step_invariants_lower_for_tlc_and_apalache_and_mark_jobs() {
    let checked = checked(&model_with(
        "fn value(n: Int) -> Int { x + n }\ninvariant i { value(1)' > x' + 0 }",
    ));
    let ordinary = backend::compile(&checked, "Model").unwrap();
    let job = ordinary
        .artifacts
        .jobs
        .iter()
        .find(|job| job.property == "i")
        .unwrap();
    assert!(job.step);
    assert!(job.config.contains("PROPERTY def_i"), "{}", job.config);
    assert!(ordinary.artifacts.source.contains("def_i == ([]["));
    assert!(
        ordinary.artifacts.source.contains("((v_x + 1))' > v_x'"),
        "{}",
        ordinary.artifacts.source
    );
    assert!(!ordinary.artifacts.source.contains("(v_x' + 0)"));
    assert!(ordinary.artifacts.source.contains(" > v_x'"));
    assert!(job.json().contains("\"step\":true"));

    let apalache = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    let source = &apalache.artifacts.source;
    assert!(source.contains("def_i =="));
    assert!(source.contains("\\/ (UNCHANGED vars)"), "{source}");
    assert!(!source.contains("def_i == ([]["), "{source}");
}

#[test]
fn native_checks_nonstuttering_seen_edges_and_reports_the_step() {
    let declarations = support::parse_file("tests/fixtures/contracts/step_invariants.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let beans = report
        .jobs
        .iter()
        .find(|job| job.property == "beans_decrease")
        .unwrap();
    assert!(beans.step);
    assert_eq!(beans.actual, Actual::Counterexample);
    let trace = beans.trace.as_ref().unwrap();
    assert_eq!(trace.steps.last().unwrap().action.name, "refill");
    assert_eq!(trace.steps.last().unwrap().changes[0].path, "beans");
    for property in [
        "parity_kept",
        "decision_final",
        "barrier_order",
        "no_new_source",
        "total_kept",
    ] {
        assert_eq!(
            report
                .jobs
                .iter()
                .find(|job| job.property == property)
                .unwrap()
                .actual,
            Actual::Holds,
            "{property}: {report:#?}"
        );
    }
    assert!(report.json().contains("\"step\":true"));

    let graph = explore::state_graph(
        &compilation.source,
        &checked,
        "main",
        &compilation.artifacts.jobs,
        16,
    )
    .unwrap();
    let refill = graph
        .transitions
        .iter()
        .find(|edge| edge.action == "refill")
        .unwrap();
    assert_eq!(refill.marks, ["beans_decrease"]);
}

#[test]
fn native_step_invariant_faults_are_located_tool_errors() {
    let source = "state tick: 0..1\nstate values: Map(Int, Bool)\ninit { tick = 0\nvalues = {:} }\naction go { require tick == 0\nnext { tick' = 1 } }\nstep { choose { go\nnext {} } }\ninvariant lookup { values'[1] }\nspec main {}\n";
    let checked = checked(source);
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let lookup = report
        .jobs
        .iter()
        .find(|job| job.property == "lookup")
        .unwrap();
    assert_eq!(lookup.actual, Actual::ToolError);
    let error = lookup.error.as_deref().unwrap();
    assert!(error.contains("step-invariant.tal:9:"), "{error}");
    assert!(error.contains("map lookup key is absent"), "{error}");
}

const NO_CHANGE_STEP: &str = "state x: 0..1\nstate phase[0..1]: 0..2\ninit { x = 0\nphase |-> 0 }\naction flip { require x == 0\nnext { x' = 1 } }\nstep { choose { flip\nnext {} } }\ninvariant bad { phase'[x + 1] == 0 }\nspec main {}\n";

#[test]
fn native_skips_a_step_invariant_on_a_step_that_changes_no_state() {
    let checked = checked(NO_CHANGE_STEP);
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let bad = report
        .jobs
        .iter()
        .find(|job| job.property == "bad")
        .unwrap();
    assert_eq!(bad.actual, Actual::Holds, "{report:#?}");
}

const DIVISION_STEP: &str = "state n: Int\ninit { n = 0 }\naction inc { require n < 2\nnext { n' = n + 1 } }\nstep { choose { inc\nnext {} } }\ninvariant p3 {\n  let q = 6 // (DIVISOR)\n  q > 0\n}\nspec main {}\n";

fn division_step(changing: bool) -> String {
    let divisor = if changing { "n' - n - 1" } else { "n' - n" };
    DIVISION_STEP.replace("DIVISOR", divisor)
}

fn assert_division_step(engine: &str, changing: bool, report: &talia::trace::Report) {
    let p3 = report.jobs.iter().find(|job| job.property == "p3").unwrap();
    if changing {
        assert_eq!(p3.actual, Actual::ToolError, "{engine}: {p3:#?}");
        let error = p3.error.as_deref().unwrap();
        assert!(
            error.contains("step-invariant.tal:8:11: division requires a positive divisor"),
            "{engine}: {error}"
        );
    } else {
        assert!(
            matches!(p3.actual, Actual::Holds | Actual::BoundedHolds),
            "{engine}: {p3:#?}"
        );
    }
}

#[test]
fn native_reads_a_division_of_a_step_invariant_only_on_a_step_that_changes_a_state() {
    for changing in [false, true] {
        let checked = checked(&division_step(changing));
        let compilation = backend::compile(&checked, "Model").unwrap();
        let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert_division_step("native", changing, &report);
        if !changing {
            let p3 = report.jobs.iter().find(|job| job.property == "p3");
            assert_eq!(p3.unwrap().states, Some(3), "{report:#?}");
        }
    }
}

#[test]
fn lean_certification_names_the_step_invariant_span() {
    let source = model_with("invariant i { x' >= x }");
    let declarations = parser::parse("step-invariant.tal", &source).unwrap();
    let issues = talia::certification::coverage(&declarations);
    let issue = issues
        .iter()
        .find(|issue| issue.construct == "step invariant")
        .unwrap();
    assert_eq!(issue.span.file, "step-invariant.tal");
    assert!(issue.span.line > 0);
}

mod tool_tlc;
mod tool_z3;
