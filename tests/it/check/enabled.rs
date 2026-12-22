use crate::support;

use std::{
    collections::BTreeMap,
    process::{Command, Output},
};
use talia::{backend, certification, check, explore, parser, trace::Actual};

fn checked(name: &str, source: &str) -> Result<check::Checked, talia::ast::Diagnostic> {
    check::check(parser::parse(name, source)?)
}

fn error(source: &str) -> String {
    checked("enabled-error.tal", source)
        .map(|_| ())
        .expect_err("source must be rejected")
        .message
}

fn output_text(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

#[test]
fn enabled_lowers_action_instances_and_step_to_guard_helpers() {
    let declarations = support::fixture("valid/enabled-actions");
    let checked = check::check(declarations).unwrap();
    let source = backend::compile(&checked, "Enabled")
        .unwrap()
        .artifacts
        .source;
    assert!(
        source.contains("TaliaEnabled_serve(")
            && source.contains("== (local_generated_")
            && source.contains("\\notin v_served")
            && source.contains("TaliaEnabled_step ==")
            && source.contains("(\\E local_generated_"),
        "{source}"
    );
    assert!(!source.contains("ENABLED "), "{source}");
    let apalache = backend::compile_apalache(&checked, "Enabled", Some(1)).unwrap();
    assert!(
        apalache.artifacts.source.contains("TaliaEnabled_serve(")
            && apalache.artifacts.source.contains("TaliaEnabled_step =="),
        "{}",
        apalache.artifacts.source
    );
}

#[test]
fn enabled_of_an_action_with_an_assert_is_exactly_its_real_guard() {
    let source = "state open: Bool\ninit { open = False }\naction guarded {\n  require open\n  assert probe { False }\n  next {}\n}\naction open_gate { next { open' = True } }\nstep { choose { guarded\nopen_gate } }\nderived can_run = enabled guarded\ninvariant enabled_is_guard { can_run == open }\nspec main { expect Counterexample for probe }\n";
    let checked = checked("enabled-assert-guard.tal", source).unwrap();
    assert!(check::warnings(&checked).is_empty());
    let compilation = backend::compile(&checked, "EnabledAssert").unwrap();
    assert!(
        compilation
            .artifacts
            .source
            .contains("TaliaEnabled_guarded == v_open"),
        "{}",
        compilation.artifacts.source
    );
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert_eq!(
        report
            .jobs
            .iter()
            .find(|job| job.property == "enabled_is_guard")
            .unwrap()
            .actual,
        Actual::Holds,
        "{report:#?}"
    );
    assert_eq!(
        report
            .jobs
            .iter()
            .find(|job| job.property == "probe")
            .unwrap()
            .actual,
        Actual::Counterexample,
        "{report:#?}"
    );
}

#[test]
fn assert_conditions_may_use_enabled_and_still_participate_in_cycle_checks() {
    let source = "state ready: Bool\ninit { ready = False }\naction target { require ready\nnext {} }\naction probe {\n  assert target_available { enabled target }\n  next { ready' = True }\n}\nstep { choose { target\nprobe } }\nspec main { expect Counterexample for target_available }\n";
    let checked = checked("assert-enabled.tal", source).unwrap();
    let compilation = backend::compile(&checked, "AssertEnabled").unwrap();
    assert!(
        compilation
            .artifacts
            .source
            .contains("TaliaEnabled_target == v_ready"),
        "{}",
        compilation.artifacts.source
    );
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let assertion = report
        .jobs
        .iter()
        .find(|job| job.property == "target_available")
        .unwrap();
    assert_eq!(assertion.actual, Actual::Counterexample, "{assertion:#?}");
    assert_eq!(
        assertion
            .trace
            .as_ref()
            .unwrap()
            .steps
            .last()
            .unwrap()
            .action
            .name,
        "probe"
    );

    let self_test = "state n: Int\ninit { n = 0 }\naction risky { assert self_enabled { enabled risky }\nnext {} }\nstep { risky }\n";
    assert_eq!(
        error(self_test),
        "risky cannot test whether it is itself enabled"
    );

    let cycle = "state n: Int\ninit { n = 0 }\naction a { assert b_enabled { enabled b }\nnext {} }\naction b { assert a_enabled { enabled a }\nnext {} }\nstep { a }\n";
    assert_eq!(
        error(cycle),
        "enabled forms a cycle: a requires enabled b, and b requires enabled a"
    );
}

#[test]
fn enabled_test_oracle_emits_tlc_enabled() {
    let directory = std::env::temp_dir().join(format!(
        "talia-enabled-oracle-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "compile",
            "tests/compiler/fixtures/valid/enabled-actions.tal",
            "--module",
            "Enabled",
            "--out",
        ])
        .arg(&directory)
        .env("TALIA_TEST_TLC_ENABLED", "1")
        .output()
        .unwrap();
    let text = output_text(&output);
    assert!(output.status.success(), "{text}");
    let tla = std::fs::read_to_string(directory.join("Enabled.tla")).unwrap();
    assert!(
        tla.contains("TaliaEnabled_serve(") && tla.contains("== ENABLED action_serve("),
        "{tla}"
    );
    assert!(tla.contains("TaliaEnabled_step == ENABLED Next"), "{tla}");
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn enabled_diagnostics_cover_arguments_values_self_cycles_and_updates() {
    let prelude = "state count: Int\ninit { count = 0 }\n";
    let bare = format!(
        "const procs = {{1}}\n{prelude}action serve(p: Int) {{ next {{}} }}\nstep {{ choose p in procs {{ serve(p) }} }}\ninvariant bad {{ enabled serve }}\nspec main {{}}\n"
    );
    assert_eq!(
        error(&bare),
        "enabled serve needs arguments; for some instance write any p in procs { enabled serve(p) }"
    );

    let state = format!(
        "{prelude}step {{ next {{}} }}\ninvariant bad {{ enabled count }}\nspec main {{}}\n"
    );
    assert_eq!(
        error(&state),
        "enabled takes an action, a group, one instance, or step; count is a state variable"
    );

    let update = format!(
        "{prelude}update bump() {{ count' = count + 1 }}\nstep {{ next {{}} }}\ninvariant bad {{ enabled bump() }}\nspec main {{}}\n"
    );
    assert_eq!(
        error(&update),
        "bump is an update, not a transition; it has no enabled state"
    );

    let self_test = format!(
        "{prelude}action risky {{ require enabled risky\nnext {{}} }}\nstep {{ risky }}\nspec main {{}}\n"
    );
    assert_eq!(
        error(&self_test),
        "risky cannot test whether it is itself enabled"
    );

    let cycle = format!(
        "{prelude}action a {{ require enabled b\nnext {{}} }}\naction b {{ require enabled a\nnext {{}} }}\nstep {{ a }}\nspec main {{}}\n"
    );
    assert_eq!(
        error(&cycle),
        "enabled forms a cycle: a requires enabled b, and b requires enabled a"
    );

    let indirect = format!(
        "{prelude}fn b_enabled() -> Bool {{ enabled b }}\naction a {{ require b_enabled()\nnext {{}} }}\naction b {{ require enabled a\nnext {{}} }}\nstep {{ a }}\nspec main {{}}\n"
    );
    assert_eq!(
        error(&indirect),
        "enabled forms a cycle: a requires b_enabled, which tests enabled b, and b requires enabled a"
    );
}

#[test]
fn enabled_rejects_self_enabledness_through_a_derived_value() {
    let source = "state x: Int\ninit { x = 0 }\nderived can_bump = enabled bump\naction bump {\n  require can_bump\n  next { x' = x + 1 }\n}\nstep { bump }\nspec main {}\n";
    assert_eq!(
        error(source),
        "bump cannot test whether it is itself enabled"
    );
}

#[test]
fn enabled_names_a_derived_value_in_a_two_action_cycle() {
    let source = "state x: Int\ninit { x = 0 }\nderived b_enabled = enabled b\naction a {\n  require b_enabled\n  next { x' = x + 1 }\n}\naction b {\n  require enabled a\n  next { x' = x - 1 }\n}\nstep { choose { a\nb } }\nspec main {}\n";
    assert_eq!(
        error(source),
        "enabled forms a cycle: a requires b_enabled, which tests enabled b, and b requires enabled a"
    );
}

#[test]
fn enabled_follows_a_derived_value_into_a_function() {
    let source = "state x: Int\ninit { x = 0 }\nfn b_is_enabled() -> Bool { enabled b }\nderived can_run_b = b_is_enabled()\naction a {\n  require can_run_b\n  next { x' = x + 1 }\n}\naction b {\n  require enabled a\n  next { x' = x - 1 }\n}\nstep { choose { a\nb } }\nspec main {}\n";
    assert_eq!(
        error(source),
        "enabled forms a cycle: a requires can_run_b, which uses b_is_enabled, which tests enabled b, and b requires enabled a"
    );
}

#[test]
fn enabled_allows_a_non_cyclic_derived_guard() {
    let source = "state x: 0..3\ninit { x = 0 }\naction bump {\n  require x < 3\n  next { x' = x + 1 }\n}\nderived can_bump = enabled bump\naction observe {\n  require can_bump\n  next {}\n}\nstep { choose { bump\nobserve } }\nspec main {}\n";
    checked("enabled-derived-guard.tal", source).unwrap();
}

#[test]
fn enabled_is_state_level_contextual_and_certification_rejects_its_span() {
    let constant =
        "state n: Int\nconst bad = enabled step\ninit { n = 0 }\nstep { next {} }\nspec main {}\n";
    assert!(error(constant).contains("enabled is allowed only"));
    let assumption = "state n: Int\ninit { n = 0 }\nstep { next {} }\nassume bad { enabled step }\nspec main {}\n";
    assert!(error(assumption).contains("enabled is allowed only"));
    let initial = "state n: Int\ninit { n = if enabled step { 1 } else { 0 } }\nstep { next {} }\nspec main {}\n";
    assert!(error(initial).contains("enabled is allowed only"));
    let range = "state n: 0..enabled step\ninit { n = 0 }\nstep { next {} }\nspec main {}\n";
    assert!(error(range).contains("enabled is allowed only"));
    let scenario = "param p: Bool\nstate n: Int\ninit { n = 0 }\nstep { next {} }\nscenario bad { p = enabled step }\nspec main {}\n";
    assert!(
        error(scenario).contains("scenario values must be literals")
            || error(scenario).contains("enabled is allowed only")
    );

    let contextual = "fn enabled(value: Int) -> Bool { value > 0 }\nstate n: Int\ninit { n = 0 }\nstep { next {} }\ninvariant okay { enabled(1) }\nspec main {}\n";
    checked("contextual-enabled.tal", contextual).unwrap();

    let source = "state n: Int\ninit { n = 0 }\nstep { next {} }\ninvariant okay { enabled step }\nspec main {}\n";
    let declarations = parser::parse("certify-enabled.tal", source).unwrap();
    let issues = certification::coverage(&declarations);
    assert!(issues.iter().any(|issue| {
        issue.construct == "enabled predicate"
            && issue.span.file == "certify-enabled.tal"
            && issue.span.line == 4
    }));

    let rejected = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/compiler/fixtures/valid/enabled-actions.tal",
            "--engine",
            "native",
            "--certify-translation",
        ])
        .env("TALIA_LEAN", "/definitely/missing/lean")
        .output()
        .unwrap();
    let text = output_text(&rejected);
    assert_eq!(rejected.status.code(), Some(2), "{text}");
    assert!(text.contains("enabled predicate"), "{text}");
    assert!(text.contains("enabled-actions.tal:18"), "{text}");
    assert!(!text.contains("cannot run Lean"), "{text}");
}

#[test]
fn enabled_write_fault_is_not_evaluated_and_unreachable_action_warns() {
    let source = "state n: Int\ninit { n = 0 }\naction risky { next { n' = pick {x in {1} | x > 1} } }\nstep { next {} }\ninvariant guard_only { enabled risky }\nspec main { expect Holds for guard_only }\n";
    let checked = checked("guard-only.tal", source).unwrap();
    let warnings = check::warnings(&checked);
    assert_eq!(warnings.len(), 1);
    assert_eq!(
        warnings[0].message,
        "risky is used in enabled but never runs as a step; its writes are not checked"
    );
    let source = backend::compile(&checked, "GuardOnly")
        .unwrap()
        .artifacts
        .source;
    let helper = source
        .lines()
        .find(|line| line.starts_with("TaliaEnabled_risky"))
        .unwrap();
    assert!(helper.ends_with("== TRUE"), "{helper}");
}

#[test]
fn enabled_keeps_the_located_constant_empty_choice_error() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/enabled/empty-choice.tal",
            "--engine",
            "native",
        ])
        .output()
        .unwrap();
    let text = output_text(&output);
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(
        text.contains("empty-choice.tal:6:22: choose has no candidates (empty choice)"),
        "{text}"
    );
}

#[test]
fn enabled_treats_a_dependent_empty_choice_as_disabled() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/enabled/dependent-empty-choice.tal",
            "--engine",
            "native",
        ])
        .output()
        .unwrap();
    let text = output_text(&output);
    assert!(output.status.success(), "{text}");
    assert!(!text.contains("empty choice"), "{text}");
}

#[test]
fn enabled_may_name_a_derived_value() {
    let source = "state x: 0..3\ninit { x = 0 }\naction bump {\n  require x < 3\n  next { x' = x + 1 }\n}\nstep {\n  choose {\n    bump\n    next {}\n  }\n}\nderived can_bump = enabled bump\ninvariant i { can_bump <=> x < 3 }\nspec main {}\n";
    let checked = checked("enabled-derived.tal", source).unwrap();
    let source = backend::compile(&checked, "EnabledDerived")
        .unwrap()
        .artifacts
        .source;
    assert!(source.contains("TaliaEnabled_bump"), "{source}");
}

#[cfg(feature = "test-hooks")]
mod tool_tlc;
