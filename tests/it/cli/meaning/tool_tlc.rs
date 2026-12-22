use super::*;
use crate::support;

fn tlc(test: &str) -> bool {
    support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
}

#[test]
fn tlc_gives_the_element_of_pick_that_native_gives() {
    if tlc("tlc_gives_the_element_of_pick_that_native_gives") {
        return;
    }
    let output = check("pick_unordered", &["--engine", "tlc"]);
    let report = report(&output);
    for job in report["jobs"].as_array().unwrap() {
        assert_eq!(job["actual"], "Holds", "{job}");
    }
}

#[test]
fn tlc_gives_the_enum_order_of_pick_and_folds_that_native_gives() {
    if tlc("tlc_gives_the_enum_order_of_pick_and_folds_that_native_gives") {
        return;
    }
    for file in ["pick_enums", "fold_order"] {
        let arguments = [
            "--engine",
            "tlc",
            "--workers",
            "4",
            "--memory-limit",
            "4000",
        ];
        let report = report(&check(file, &arguments));
        for job in report["jobs"].as_array().unwrap() {
            assert_eq!(job["actual"], "Holds", "{file}: {job}");
        }
    }
}

#[test]
fn tlc_index_of_gives_the_first_position_or_an_error() {
    if tlc("tlc_index_of_gives_the_first_position_or_an_error") {
        return;
    }
    let report = report(&check("index_of_state", &["--engine", "tlc"]));
    for job in report["jobs"].as_array().unwrap() {
        assert_eq!(job["actual"], "Holds", "{job}");
    }
    let output = check("index_of_absent", &["--engine", "tlc"]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(
        output_text(&output).contains("list.index_of element is absent"),
        "{output:?}"
    );
}

#[test]
fn tlc_slice_bounds_follow_python() {
    if tlc("tlc_slice_bounds_follow_python") {
        return;
    }
    let report = report(&check("slice_bounds", &["--engine", "tlc"]));
    for job in report["jobs"].as_array().unwrap() {
        assert_eq!(job["actual"], "Holds", "{job}");
    }
}

#[test]
fn tlc_evaluates_an_argument_that_the_body_does_not_read() {
    if tlc("tlc_evaluates_an_argument_that_the_body_does_not_read") {
        return;
    }
    for (file, text) in LAZY_ARGUMENTS {
        let output = check(file, &["--engine", "tlc", "--strict-tla"]);
        assert_eq!(output.status.code(), Some(1), "{file}: {output:?}");
        let report = report(&output);
        let job = job(&report, "p");
        assert_eq!(job["actual"], "ToolError", "{file}: {report}");
        let error = job["error"].as_str().unwrap_or_default();
        assert!(error.contains(text), "{file}: {report}");
    }
    assert_results(
        "lazy_ok",
        &["--engine", "tlc", "--strict-tla"],
        &[("p", "Holds")],
    );
}

const LAZY_ARGUMENTS: [(&str, &str); 5] = [
    ("lazy_arg", "division requires a positive divisor"),
    ("lazy_range", "v is outside its declared range"),
    ("lazy_branch", "division requires a positive divisor"),
    ("lazy_action", "map lookup key is absent"),
    ("lazy_operator", "8:33: v is outside its declared range"),
];

#[test]
fn tlc_warns_at_an_argument_that_the_body_does_not_read() {
    if tlc("tlc_warns_at_an_argument_that_the_body_does_not_read") {
        return;
    }
    for (file, _) in LAZY_ARGUMENTS {
        let report = report(&check(file, &["--engine", "tlc"]));
        assert_eq!(job(&report, "p")["actual"], "Holds", "{file}: {report}");
        let warned = report["warnings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|warning| warning["kind"] == "unread_argument");
        assert!(warned, "{file}: {report}");
    }
    assert_results("lazy_ok", &["--engine", "tlc"], &[("p", "Holds")]);
}

#[test]
fn tlc_keeps_its_answers_at_stopped_states() {
    if tlc("tlc_keeps_its_answers_at_stopped_states") {
        return;
    }
    assert_results(
        "stopped_always",
        &["--engine", "tlc"],
        &[
            ("a1", "Counterexample"),
            ("a2", "Holds"),
            ("a3", "Holds"),
            ("a4", "Counterexample"),
            ("a5", "Counterexample"),
            ("a6", "Holds"),
        ],
    );
}

#[test]
fn parity_agrees_on_the_six_forms_at_stopped_states() {
    if tlc("parity_agrees_on_the_six_forms_at_stopped_states") {
        return;
    }
    let output = check("stopped_always", &["--engine", "parity"]);
    let report = report(&output);
    assert_eq!(
        report["comparison"]["engines_disagree_count"], 0,
        "{report}"
    );
    assert_eq!(job(&report, "a2")["actual"], "Holds", "{report}");
    assert_eq!(job(&report, "a1")["actual"], "Counterexample", "{report}");
}

#[test]
fn tlc_evaluates_an_update_argument_only_with_the_strict_flag() {
    if tlc("tlc_evaluates_an_update_argument_only_with_the_strict_flag") {
        return;
    }
    update_arguments_are_evaluated(&["--engine", "tlc", "--strict-tla"], "Holds");
    for (file, _) in UPDATE_ARGUMENTS {
        let report = report(&check(file, &["--engine", "tlc"]));
        assert_eq!(job(&report, "p")["actual"], "Holds", "{file}: {report}");
        let warned = report["warnings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|warning| warning["kind"] == "unread_argument");
        assert!(warned, "{file}: {report}");
    }
    for file in UPDATE_TWINS {
        assert_results(file, &["--engine", "tlc"], &[("p", "Holds")]);
    }
}
