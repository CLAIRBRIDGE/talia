use crate::support;
use serde_json::Value;
use std::process::Command;
use talia::{backend, check, parser};

const MODELS: &str = "tests/fixtures/bounded_unreached";
const UNREACHED: &str = include_str!("../../fixtures/bounded_unreached/unreached.tal");
const REACHED: &str = include_str!("../../fixtures/bounded_unreached/reached.tal");

fn report(model: &str, engine: &str) -> Value {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            &format!("{MODELS}/{model}.tal"),
            "--engine",
            engine,
        ])
        .args([
            "--length",
            "1",
            "--memory-limit",
            "3072",
            "--property",
            "ok",
        ])
        .args(["--json", "--timeout", "30"])
        .output()
        .unwrap();
    serde_json::from_slice::<Value>(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{model} / {engine}: {error}: {}",
            String::from_utf8_lossy(&output.stderr)
        )
    })["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "ok")
        .unwrap()
        .clone()
}

#[test]
fn bounded_unreached_apalache_drops_only_the_proved_arm() {
    for (source, folds) in [
        (UNREACHED.into(), false),
        (REACHED.into(), true),
        (UNREACHED.replace("-3..5", "Int"), true),
        (UNREACHED.replace("n > 100", "n // n > 100"), true),
        (UNREACHED.replace("n > 100", "n > 5"), false),
        (UNREACHED.replace("n > 100", "n > 4"), true),
        (format!("{UNREACHED}\ninvariant uses_ok {{ ok }}\n"), true),
    ] {
        let parsed = parser::parse("bounded-unreached.tal", &source)
            .unwrap_or_else(|error| panic!("{source}\n{error:?}"));
        let checked = check::check(parsed).unwrap_or_else(|error| panic!("{source}\n{error:?}"));
        let input = backend::compile_apalache(&checked, "Model", Some(1))
            .unwrap()
            .artifacts
            .source;
        assert_eq!(input.contains("ApaFoldSet("), folds, "{source}\n{input}");
    }
}

fn check_cases(engine: &str) {
    for (model, result) in [
        ("unreached", "BoundedHolds"),
        ("reached", "Counterexample"),
        ("bad_write", "ToolError"),
    ] {
        let job = report(model, engine);
        assert_eq!(job["actual"], result, "{engine}/{model}: {job}");
        if model == "reached" {
            assert!(job["trace"].is_object(), "{engine}/{model}: {job}");
        }
        if model == "bad_write" {
            assert!(
                job["error"]
                    .as_str()
                    .unwrap()
                    .contains("n is outside its declared range"),
                "{engine}/{model}: {job}"
            );
        }
    }
}

#[test]
fn bounded_unreached_symbolic_preserves_reached_checks() {
    if support::skip_without(
        "Z3",
        talia::symbolic::solver::discover().is_ok(),
        "bounded_unreached_symbolic_preserves_reached_checks",
    ) {
        return;
    }
    check_cases("symbolic");
}

mod tool_apalache {
    use super::*;

    #[test]
    fn bounded_unreached_apalache_preserves_reached_checks() {
        if support::skip_without(
            "Apalache",
            talia::trace::discover_apalache().is_ok(),
            "bounded_unreached_apalache_preserves_reached_checks",
        ) {
            return;
        }
        check_cases("apalache");
    }
}
