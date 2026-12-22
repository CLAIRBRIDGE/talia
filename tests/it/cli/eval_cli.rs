use serde_json::Value;
use std::process::{Command, Output};

const MODEL: &str = "tests/fixtures/eval/model.tal";

fn run(arguments: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(arguments)
        .output()
        .unwrap()
}

fn text(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

#[test]
fn eval_prints_every_value_kind_in_talia_syntax() {
    for (expression, expected) in [
        ("base + 2", "5"),
        ("True", "True"),
        ("\"hello\"", "\"hello\""),
        ("Safe", "Safe"),
        ("{2, 1}", "{1, 2}"),
        ("[1, 2]", "[1, 2]"),
        ("(1, False)", "(1, False)"),
        ("{1: True, 2: False}", "{1: True, 2: False}"),
        ("Pair(left: 7, ready: True)", "Pair(left: 7, ready: True)"),
        ("Notice(code: 8)", "Notice(code: 8)"),
    ] {
        let output = run(&["eval", MODEL, "--scenario", "small", expression]);
        let message = text(&output);
        assert!(output.status.success(), "{expression}: {message}");
        assert_eq!(String::from_utf8_lossy(&output.stdout).trim(), expected);
    }
}

#[test]
fn eval_uses_scenarios_qualified_names_and_report_json_values() {
    let default_selection = run(&["eval", MODEL, "configured + 1"]);
    assert!(
        default_selection.status.success(),
        "{}",
        text(&default_selection)
    );
    assert_eq!(
        String::from_utf8_lossy(&default_selection.stdout).trim(),
        "5"
    );

    let helper = run(&["eval", MODEL, "plus_configured(2)"]);
    assert!(helper.status.success(), "{}", text(&helper));
    assert_eq!(String::from_utf8_lossy(&helper.stdout).trim(), "6");

    let scenario = run(&["eval", MODEL, "--scenario", "small", "configured + 1"]);
    assert!(scenario.status.success(), "{}", text(&scenario));
    assert_eq!(String::from_utf8_lossy(&scenario.stdout).trim(), "5");

    let qualified = run(&["eval", MODEL, "--scenario", "small", "lib.answer + 3"]);
    assert!(qualified.status.success(), "{}", text(&qualified));
    assert_eq!(String::from_utf8_lossy(&qualified.stdout).trim(), "42");

    let json = run(&["eval", MODEL, "--scenario", "small", "--json", "{1, 2}"]);
    assert!(json.status.success(), "{}", text(&json));
    let value: Value = serde_json::from_slice(&json.stdout).unwrap();
    assert_eq!(
        value,
        serde_json::json!({"value": {"set": [1, 2]}, "type": "Set(Int)"})
    );
}

#[test]
fn eval_lists_every_scenario_value_when_unfiltered_results_differ() {
    let output = run(&[
        "eval",
        "tests/fixtures/eval/scenario-values.tal",
        "configured",
    ]);
    let message = text(&output);
    assert_eq!(output.status.code(), Some(2), "{message}");
    assert_eq!(
        message.trim(),
        "small: 3, large: 5; pick one with --scenario"
    );
}

#[test]
fn eval_rejects_state_primes_actions_unbound_parameters_and_print() {
    for (expression, expected) in [
        (
            "count",
            "count is state; talia eval evaluates constant expressions",
        ),
        ("count'", "primed state values may be read only inside next"),
        ("advance", "advance cannot be used as a value here"),
    ] {
        let output = run(&["eval", MODEL, "--scenario", "small", expression]);
        let message = text(&output);
        assert_eq!(output.status.code(), Some(2), "{expression}: {message}");
        assert!(message.contains("<eval>:1:1"), "{expression}: {message}");
        assert!(message.contains(expected), "{expression}: {message}");
    }

    let unbound = run(&["eval", "tests/fixtures/eval/unbound.tal", "configured"]);
    let message = text(&unbound);
    assert_eq!(unbound.status.code(), Some(2), "{message}");
    assert!(
        message.contains("parameter configured is unbound"),
        "{message}"
    );
    assert!(message.contains("no scenarios bind it"), "{message}");

    let print = run(&["validate", "tests/fixtures/eval/print.tal"]);
    let message = text(&print);
    assert_eq!(print.status.code(), Some(2), "{message}");
    assert!(
        message.contains(
            "Talia has no print; traces show state values, and talia eval shows a constant"
        ),
        "{message}"
    );
}

#[test]
fn eval_help_documents_its_contract() {
    let output = run(&["eval", "--help"]);
    let message = text(&output);
    assert!(output.status.success(), "{message}");
    assert!(message.contains("Usage: talia eval"), "{message}");
    assert!(message.contains("--scenario <NAME>"), "{message}");
    assert!(message.contains("--json"), "{message}");
    assert!(message.contains("<EXPRESSION>"), "{message}");
}
