use std::process::{Command, Output};

const MODELS: &str = "tests/fixtures/meaning";

fn check(file: &str, arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(format!("{MODELS}/{file}.tal"))
        .args(arguments)
        .args(["--json", "--timeout", "120"])
        .env_remove("TALIA_NATIVE_DIAG")
        .output()
        .unwrap()
}

fn report(output: &Output) -> serde_json::Value {
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{error}: {}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn job<'a>(report: &'a serde_json::Value, property: &str) -> &'a serde_json::Value {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .unwrap_or_else(|| panic!("no job {property}: {report}"))
}

fn assert_results(file: &str, arguments: &[&str], expected: &[(&str, &str)]) {
    let report = report(&check(file, arguments));
    let actual = expected
        .iter()
        .map(|(property, _)| {
            let job = job(&report, property);
            (*property, job["actual"].as_str().unwrap().to_string())
        })
        .collect::<Vec<_>>();
    let expected = expected
        .iter()
        .map(|(property, result)| (*property, (*result).to_string()))
        .collect::<Vec<_>>();
    assert_eq!(actual, expected, "{file} {arguments:?}: {report}");
}

const NOT_CHECKED: &str = "stopped states not checked";

#[test]
fn removed_diagnostic_settings_do_not_change_a_result() {
    for file in ["fnrange_arg", "lazy_range"] {
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .arg("check")
            .arg(format!("{MODELS}/{file}.tal"))
            .args(["--engine", "native", "--json"])
            .env("TALIA_NATIVE_DIAG", "no-ranges,no-contracts")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1), "{file}");
        let report = report(&output);
        assert_eq!(job(&report, "p")["actual"], "ToolError", "{report}");
    }
}

#[test]
fn the_leads_to_acceptance_switch_is_gone() {
    let output = check("deadlock_real", &["--disable-opt", "leads-to-acceptance"]);
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(error.contains("leads-to-acceptance"), "{error}");
}

#[test]
fn native_range_and_laziness_results_are_errors() {
    for file in [
        "fnrange_guard",
        "fnrange_arg",
        "fnrange_result",
        "fnrange_constant",
        "lazy_arg",
        "lazy_range",
        "lazy_branch",
        "lazy_operator",
    ] {
        let output = check(file, &["--engine", "native"]);
        assert_eq!(output.status.code(), Some(1), "{file}");
    }
    assert_results("fnrange_ok", &["--engine", "native"], &[("p", "Holds")]);
    assert_results("lazy_ok", &["--engine", "native"], &[("p", "Holds")]);
}

const UPDATE_ARGUMENTS: [(&str, &str); 6] = [
    ("lazy_update", "12:15: map lookup key is absent"),
    ("lazy_update_range", "8:15: v is outside its declared range"),
    ("lazy_update_two", "11:14: map lookup key is absent"),
    ("lazy_update_nested", "10:9: map lookup key is absent"),
    ("lazy_update_choose", "12:17: map lookup key is absent"),
    ("lazy_update_require", "16:19: map lookup key is absent"),
];

const UPDATE_TWINS: [&str; 2] = ["lazy_update_ok", "lazy_update_unreached"];

fn update_arguments_are_evaluated(arguments: &[&str], holds: &str) {
    for (file, place) in UPDATE_ARGUMENTS {
        let output = check(file, arguments);
        assert_eq!(output.status.code(), Some(1), "{file}: {output:?}");
        let report = report(&output);
        let job = job(&report, "p");
        assert_eq!(job["actual"], "ToolError", "{file}: {report}");
        let place = format!("{file}.tal:{place}");
        let error = job["error"].as_str().unwrap_or_default();
        assert!(error.contains(&place), "{place}: {report}");
    }
    for file in UPDATE_TWINS {
        assert_results(file, arguments, &[("p", holds)]);
    }
}

#[test]
fn native_evaluates_each_update_argument_at_the_call() {
    update_arguments_are_evaluated(&["--engine", "native"], "Holds");
}

fn output_text(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

#[test]
fn native_index_of_gives_the_first_position_or_an_error() {
    let report = report(&check("index_of_state", &["--engine", "native"]));
    for job in report["jobs"].as_array().unwrap() {
        assert_eq!(job["actual"], "Holds", "{job}");
    }
    let output = check("index_of_absent", &["--engine", "native"]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(
        output_text(&output).contains("list.index_of element is absent"),
        "{output:?}"
    );
}

#[test]
fn native_slice_bounds_follow_python() {
    let report = report(&check("slice_bounds", &[]));
    for job in report["jobs"].as_array().unwrap() {
        assert_eq!(job["actual"], "Holds", "{job}");
    }
}

#[test]
fn native_pick_gives_the_least_element_of_the_value_order() {
    let report = report(&check("pick_unordered", &["--engine", "native"]));
    for job in report["jobs"].as_array().unwrap() {
        assert_eq!(job["actual"], "Holds", "{job}");
    }
}

#[test]
fn native_pick_and_folds_take_enum_values_in_tlc_order() {
    for file in ["pick_enums", "fold_order"] {
        let report = report(&check(file, &["--engine", "native"]));
        for job in report["jobs"].as_array().unwrap() {
            assert_eq!(job["actual"], "Holds", "{file}: {job}");
        }
    }
}

#[test]
fn the_default_path_checks_a_reduced_always_at_stopped_states() {
    let default = [
        ("a1", "Counterexample"),
        ("a2", "Counterexample"),
        ("a3", "Counterexample"),
        ("a4", "Counterexample"),
        ("a5", "Counterexample"),
        ("a6", "Holds"),
        ("a7", "Holds"),
        ("a8", "Holds"),
    ];
    assert_results("stopped_always", &["--engine", "native"], &default);
    let output = check("stopped_always", &["--engine", "native"]);
    assert_eq!(output.status.code(), Some(1));
    let report = report(&output);
    for property in ["a6", "a7"] {
        assert_eq!(job(&report, property)["reason"], NOT_CHECKED, "{report}");
    }
    assert!(job(&report, "a8")["reason"].is_null(), "{report}");
    let failure = job(&report, "a2");
    assert!(failure["trace"].is_object(), "{failure}");
    assert_results(
        "stopped_action",
        &["--engine", "native"],
        &[
            ("always_lt2", "Counterexample"),
            ("not_ev2", "Counterexample"),
        ],
    );
    assert_results(
        "stopped_initial",
        &["--engine", "native"],
        &[("always_small", "Counterexample"), ("never", "Holds")],
    );
    assert_results(
        "stopped_fair",
        &["--engine", "native"],
        &[("never_one", "Counterexample")],
    );
    let report = self::report(&check("stopped_initial", &["--engine", "native"]));
    assert_eq!(job(&report, "never")["reason"], NOT_CHECKED, "{report}");
}

#[test]
fn tlc_parity_does_not_normalize_a_formula_at_stopped_states() {
    assert_results(
        "stopped_always",
        &["--engine", "native", "--tlc-parity"],
        &[
            ("a1", "Counterexample"),
            ("a2", "Holds"),
            ("a3", "Holds"),
            ("a4", "Counterexample"),
            ("a5", "Counterexample"),
            ("a6", "Holds"),
        ],
    );
    let report = report(&check(
        "stopped_always",
        &["--engine", "native", "--tlc-parity"],
    ));
    for property in ["a2", "a3", "a6"] {
        assert_eq!(job(&report, property)["reason"], NOT_CHECKED, "{report}");
    }
}

#[test]
fn an_error_in_a_reduced_always_at_a_stopped_state_is_reported() {
    assert_results(
        "stopped_fault",
        &["--engine", "native"],
        &[("safe", "ToolError")],
    );
}

#[test]
fn a_run_over_its_memory_limit_stops_with_a_report_and_fails() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg("tests/fixtures/observe/stop_wide.tal")
        .args(["--engine", "native", "--workers", "2", "--json"])
        .args(["--memory-limit", "64", "--timeout", "60", "--exact"])
        .args(["--disable-opt", "seen-disk"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let report = report(&output);
    for job in report["jobs"].as_array().unwrap() {
        assert_eq!(job["actual"], "ToolError", "{job}");
        assert_eq!(job["matched"], false, "{job}");
        assert_eq!(job["reason"], "memory limit", "{job}");
        let error = job["error"].as_str().unwrap();
        assert!(
            error.starts_with("the run stopped at its memory limit: resident memory ")
                && error.contains("over the limit of 64 MB")
                && !error.contains("hard limit"),
            "{error}"
        );
    }
}

#[test]
fn huang_emits_no_power_of_two_loop() {
    let out = crate::support::test_folder("meaning-huang");
    let _ = std::fs::remove_dir_all(&out);
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["compile", "examples/public/ports/Huang/model.tal", "--out"])
        .arg(&out)
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let model = std::fs::read_to_string(out.join("Model.tla")).unwrap();
    assert!(model.contains("LET RECURSIVE TaliaCommonPower_"), "{model}");
    assert_eq!(model.matches("1073741824").count(), 1, "{model}");
    assert!(model.contains("TaliaPowersOfTwo =="), "{model}");
}

mod tool_tlc;
mod tool_z3;
