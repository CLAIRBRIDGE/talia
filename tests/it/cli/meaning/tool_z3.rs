use super::*;
use crate::support;

fn z3(test: &str) -> bool {
    support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test)
}

fn z3_error(file: &str, arguments: &[&str], text: &str) {
    let output = check(file, &[&["--engine", "symbolic"], arguments].concat());
    assert_ne!(output.status.code(), Some(0), "{file}: {output:?}");
    let report = report(&output);
    let job = job(&report, "p");
    assert_eq!(job["actual"], "ToolError", "{file}: {report}");
    let error = job["error"].as_str().unwrap_or_default();
    assert!(error.contains(text), "{file}: {report}");
}

#[test]
fn z3_pick_gives_the_element_of_native_and_tlc() {
    if z3("z3_pick_gives_the_element_of_native_and_tlc") {
        return;
    }
    let report = report(&check(
        "pick_unordered",
        &["--engine", "symbolic", "--length", "2"],
    ));
    for job in report["jobs"].as_array().unwrap() {
        assert_eq!(job["actual"], "BoundedHolds", "{job}");
    }
}

#[test]
fn z3_pick_takes_enum_values_in_tlc_order() {
    if z3("z3_pick_takes_enum_values_in_tlc_order") {
        return;
    }
    let report = report(&check(
        "pick_enums",
        &["--engine", "symbolic", "--length", "2"],
    ));
    for job in report["jobs"].as_array().unwrap() {
        assert_eq!(job["actual"], "BoundedHolds", "{job}");
    }
}

#[test]
fn z3_pick_with_no_order_for_a_built_set_is_a_located_limit() {
    if z3("z3_pick_with_no_order_for_a_built_set_is_a_located_limit") {
        return;
    }
    let report = report(&check(
        "pick_built_sets",
        &["--engine", "symbolic", "--length", "2"],
    ));
    let job = job(&report, "built_set");
    assert_eq!(job["actual"], "ToolError", "{job}");
    let error = job["error"].as_str().unwrap();
    assert!(error.contains("pick_built_sets.tal:12:"), "{error}");
    assert!(
        error.contains("not supported on --engine symbolic"),
        "{error}"
    );
}

#[test]
fn z3_inductive_does_not_prove_over_a_function_range() {
    if z3("z3_inductive_does_not_prove_over_a_function_range") {
        return;
    }
    let inductive = ["--inductive", "p"];
    z3_error(
        "fnrange_guard",
        &inductive,
        "v is outside its declared range",
    );
    z3_error("fnrange_arg", &inductive, "v is outside its declared range");
    z3_error(
        "fnrange_result",
        &inductive,
        "ret return value is outside its declared range",
    );
    let output = check("fnrange_ok", &["--engine", "symbolic", "--inductive", "p"]);
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let report = self::report(&output);
    assert_eq!(job(&report, "p")["actual"], "InductiveHolds", "{report}");
}

#[test]
fn z3_bounded_checks_function_ranges() {
    if z3("z3_bounded_checks_function_ranges") {
        return;
    }
    let bound = ["--length", "2"];
    z3_error("fnrange_guard", &bound, "v is outside its declared range");
    z3_error("fnrange_arg", &bound, "v is outside its declared range");
    z3_error(
        "fnrange_constant",
        &bound,
        "v is outside its declared range",
    );
    z3_error(
        "fnrange_result",
        &bound,
        "ret return value is outside its declared range",
    );
    z3_error("lazy_range", &bound, "v is outside its declared range");
    assert_results(
        "fnrange_ok",
        &["--engine", "symbolic", "--length", "2"],
        &[("p", "BoundedHolds")],
    );
}

#[test]
fn z3_checks_a_reduced_always_at_stopped_states() {
    if z3("z3_checks_a_reduced_always_at_stopped_states") {
        return;
    }
    let arguments = ["--engine", "symbolic", "--length", "5"];
    assert_results(
        "stopped_always",
        &arguments,
        &[
            ("a1", "Counterexample"),
            ("a2", "Counterexample"),
            ("a3", "Counterexample"),
            ("a4", "Counterexample"),
            ("a5", "Counterexample"),
            ("a6", "BoundedHolds"),
            ("a7", "BoundedHolds"),
            ("a8", "BoundedHolds"),
        ],
    );
    let report = self::report(&check("stopped_always", &arguments));
    for property in ["a6", "a7"] {
        assert_eq!(job(&report, property)["reason"], NOT_CHECKED, "{report}");
    }
    assert!(job(&report, "a8")["reason"].is_null(), "{report}");
    assert_results(
        "stopped_action",
        &arguments,
        &[
            ("always_lt2", "Counterexample"),
            ("not_ev2", "Counterexample"),
        ],
    );
    assert_results(
        "stopped_initial",
        &arguments,
        &[("always_small", "Counterexample")],
    );
    assert_results(
        "stopped_fair",
        &arguments,
        &[("never_one", "Counterexample")],
    );
    assert_results("stopped_fault", &arguments, &[("safe", "ToolError")]);
}

#[test]
fn z3_reports_no_deadlock_and_native_does() {
    if z3("z3_reports_no_deadlock_and_native_does") {
        return;
    }
    assert_results(
        "deadlock_real",
        &["--engine", "symbolic", "--length", "3"],
        &[("ok", "BoundedHolds")],
    );
    assert_results(
        "deadlock_real",
        &["--engine", "native"],
        &[("ok", "Deadlock")],
    );
}

#[test]
fn z3_evaluates_each_update_argument_at_the_call() {
    if z3("z3_evaluates_each_update_argument_at_the_call") {
        return;
    }
    let arguments = ["--engine", "symbolic", "--length", "3"];
    update_arguments_are_evaluated(&arguments, "BoundedHolds");
}
