use super::tool_apalache_inductive::{
    assert_replayed_cti, job, talia_check_inductive_parity, talia_check_with,
};
use super::*;
use serde_json::Value;

fn tools(test: &str) -> bool {
    !support::skip_without("Z3", symbolic::solver::discover().is_ok(), test)
        && !support::skip_without("Apalache", apalache().is_some(), test)
}

fn scenario_job<'a>(report: &'a Value, property: &str, scenario: &str, engine: &str) -> &'a Value {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| {
            job["property"] == property && job["scenario"] == scenario && job["engine"] == engine
        })
        .unwrap_or_else(|| panic!("no {engine} job {property} {scenario}: {report:#}"))
}

fn parity(fixture: &str, property: &str) -> (Option<i32>, Value, String) {
    talia_check_inductive_parity(&format!("tests/fixtures/inductive/{fixture}.tal"), property)
}

fn assert_both(report: &Value, property: &str, class: &str) {
    for engine in ["symbolic", "apalache"] {
        let side = job(report, property, engine);
        if class == "NotInductive" {
            assert_replayed_cti(side);
        } else {
            assert_eq!(side["actual"], class, "{engine} {property}: {side:#}");
        }
    }
}

#[test]
fn inductive_with_a_constraint_agrees() {
    if !tools("inductive_with_a_constraint_agrees") {
        return;
    }
    let (code, report, text) = parity("constraint", "not_four");
    assert_eq!(code, Some(0), "{text}");
    assert_both(&report, "not_four", "InductiveHolds");
    let (code, report, text) = parity("constraint", "not_three");
    assert_eq!(code, Some(1), "{text}");
    assert_both(&report, "not_three", "NotInductive");
}

#[test]
fn inductive_with_an_action_constraint_agrees() {
    if !tools("inductive_with_an_action_constraint_agrees") {
        return;
    }
    let (code, report, text) = parity("action_constraint", "not_three");
    assert_eq!(code, Some(1), "{text}");
    assert_both(&report, "not_three", "NotInductive");
    let (code, report, text) = parity("action_constraint", "in_range");
    assert_eq!(code, Some(0), "{text}");
    assert_both(&report, "in_range", "InductiveHolds");
}

#[test]
fn a_range_bounded_by_a_scenario_constant_has_each_scenario_s_start() {
    if !tools("a_range_bounded_by_a_scenario_constant_has_each_scenario_s_start") {
        return;
    }
    let (code, report, text) = parity("scenario_range", "not_three");
    assert_eq!(code, Some(1), "{text}");
    for engine in ["symbolic", "apalache"] {
        let small = scenario_job(&report, "not_three", "small", engine);
        assert_eq!(small["actual"], "InductiveHolds", "{small:#}");
        let big = scenario_job(&report, "not_three", "big", engine);
        assert_replayed_cti(big);
    }
}

#[test]
fn an_int_field_with_no_range_is_any_int() {
    if !tools("an_int_field_with_no_range_is_any_int") {
        return;
    }
    let (code, report, text) = parity("record_int", "no_hits");
    assert_eq!(code, Some(1), "{text}");
    assert_both(&report, "no_hits", "NotInductive");
}

#[test]
fn an_invariant_that_no_state_holds_fails_at_init() {
    if !tools("an_invariant_that_no_state_holds_fails_at_init") {
        return;
    }
    let (code, report, text) = parity("never", "never");
    assert_eq!(code, Some(1), "{text}");
    for engine in ["symbolic", "apalache"] {
        let base = job(&report, "never", engine);
        assert_eq!(base["actual"], "Counterexample", "{base:#}");
        assert_eq!(base["trace"]["steps"].as_array().unwrap().len(), 1);
        assert_eq!(base["replay"]["checked"], true, "{base:#}");
    }
}

#[test]
fn a_model_with_no_initial_state_is_an_error_on_both_engines() {
    if !tools("a_model_with_no_initial_state_is_an_error_on_both_engines") {
        return;
    }
    let (code, report, text) = parity("empty_init", "seven");
    assert_eq!(code, Some(1), "{text}");
    let z3 = job(&report, "seven", "symbolic");
    assert_eq!(z3["actual"], "ToolError", "{z3:#}");
    assert_eq!(z3["error"], "initial condition has no state", "{z3:#}");
    let apalache = job(&report, "seven", "apalache");
    assert_eq!(apalache["actual"], "ToolError", "{apalache:#}");
    assert!(
        apalache["error"]
            .as_str()
            .unwrap()
            .ends_with("choose has no candidates (empty choice)"),
        "{apalache:#}"
    );
    assert!(!text.contains("inductive: proved"), "{text}");
}

#[test]
fn a_base_run_with_no_initial_state_is_the_z3_error() {
    let temporary = TempDir::new();
    let fake = temporary.0.join("fake-apalache");
    fs::write(
        &fake,
        "#!/bin/sh\nconfig=$(echo \"$*\" | sed 's/.*--config=\\([^ ]*\\).*/\\1/')\n\
         awk '/^INIT /{print \"  > Set the initialization predicate to \" $2 \" \"} \
         /^NEXT /{print \"  > Set the transition predicate to \" $2 \" \"}' \"$config\"\n\
         echo 'The outcome is: ExecutionsTooShort'\nexit 0\n",
    )
    .unwrap();
    let mut permissions = fs::metadata(&fake).unwrap().permissions();
    std::os::unix::fs::PermissionsExt::set_mode(&mut permissions, 0o755);
    fs::set_permissions(&fake, permissions).unwrap();
    let fake = fake.to_string_lossy().to_string();
    let (code, report, text) = talia_check_with(
        super::tool_apalache_inductive::INDUCTION,
        &["--engine", "apalache", "--inductive", "strengthened"],
        &[("TALIA_APALACHE", &fake)],
    );
    assert_eq!(code, Some(1), "{text}");
    let base = job(&report, "strengthened", "apalache");
    assert_eq!(base["actual"], "ToolError", "{base:#}");
    assert_eq!(base["error"], "initial condition has no state", "{base:#}");
    assert!(!text.contains("inductive: proved"), "{text}");
}
