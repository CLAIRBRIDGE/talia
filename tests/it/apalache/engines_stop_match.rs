use super::engines::{ENGINES, tools_available};
use serde_json::Value;
use std::process::{Command, Output};

const MODELS: &str = "tests/fixtures/stop_match";

fn run(model: &str, engine: &str, json: bool) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(format!("{MODELS}/{model}.tal"))
        .args(["--engine", engine, "--timeout", "120"])
        .args(match engine {
            "tlc" => &["--workers", "1", "--memory-limit", "1024"][..],
            "symbolic" => &["--length", "5"][..],
            "apalache" => &["--length", "5", "--memory-limit", "3072"][..],
            _ => &[][..],
        })
        .args(if json { &["--json"][..] } else { &[][..] })
        .output()
        .unwrap()
}

fn check(model: &str, engine: &str) -> (Option<i32>, Value) {
    let output = run(model, engine, true);
    let report = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{model} on {engine}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    (output.status.code(), report)
}

fn jobs<'a>(report: &'a Value, property: &str) -> Vec<&'a Value> {
    let jobs: Vec<_> = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|job| job["property"] == property)
        .collect();
    assert!(!jobs.is_empty(), "job {property}: {report:#}");
    jobs
}

fn result(report: &Value, property: &str, actual: &str, matched: bool, engine: &str) {
    for job in jobs(report, property) {
        assert_eq!(job["actual"], actual, "{engine} {property}: {report:#}");
        assert_eq!(job["matched"], matched, "{engine} {property}: {report:#}");
    }
}

fn range_error(report: &Value, property: &str, place: &str, engine: &str) {
    for job in jobs(report, property) {
        assert_eq!(
            job["actual"], "ToolError",
            "{engine} {property}: {report:#}"
        );
        let error = job["error"].as_str().unwrap_or_default();
        assert!(error.contains(place), "{engine} {property}: {report:#}");
    }
}

mod tool_apalache {
    use super::*;

    #[test]
    fn a_counterexample_found_before_a_range_error_is_matched_on_every_engine() {
        if !tools_available(
            "a_counterexample_found_before_a_range_error_is_matched_on_every_engine",
        ) {
            return;
        }
        let place = "own_range.tal:2:10: x is outside its declared range";
        for engine in ENGINES {
            let (code, report) = check("own_range", engine);
            assert_eq!(code, Some(1), "{engine}: {report:#}");
            result(&report, "small", "Counterexample", true, engine);
            assert!(jobs(&report, "small")[0]["trace"].is_object(), "{engine}");
            range_error(&report, "<structural>", place, engine);

            let (code, report) = check("own_range_holds", engine);
            assert_eq!(code, Some(1), "{engine}: {report:#}");
            result(&report, "small", "Counterexample", false, engine);
            let place = "own_range_holds.tal:2:10: x is outside its declared range";
            range_error(&report, "<structural>", place, engine);
        }
        let text = String::from_utf8_lossy(&run("own_range", "native", false).stdout).into_owned();
        assert!(text.contains("✓ small has a counterexample "), "{text}");
        assert!(!text.contains("the search stopped"), "{text}");
        assert!(text.contains("x is outside its declared range"), "{text}");
    }

    #[test]
    fn a_witness_found_before_a_range_error_is_matched_on_every_engine() {
        if !tools_available("a_witness_found_before_a_range_error_is_matched_on_every_engine") {
            return;
        }
        let place = "reach_before_error.tal:2:10: x is outside its declared range";
        for engine in ENGINES {
            let (code, report) = check("reach_before_error", engine);
            assert_eq!(code, Some(1), "{engine}: {report:#}");
            result(&report, "three", "Witness", true, engine);
            range_error(&report, "<structural>", place, engine);
        }
    }

    #[test]
    fn an_error_before_the_expected_counterexample_is_not_matched_on_any_engine() {
        if !tools_available(
            "an_error_before_the_expected_counterexample_is_not_matched_on_any_engine",
        ) {
            return;
        }
        let place = "error_before_violation.tal:2:10: x is outside its declared range";
        for engine in ENGINES {
            let (code, report) = check("error_before_violation", engine);
            assert_eq!(code, Some(1), "{engine}: {report:#}");
            range_error(&report, "small", place, engine);
            result(&report, "small", "ToolError", false, engine);
            range_error(&report, "<structural>", place, engine);
        }
    }

    #[test]
    fn parity_agrees_on_a_counterexample_found_before_a_range_error() {
        let test = "parity_agrees_on_a_counterexample_found_before_a_range_error";
        talia::test_tools::require_tool("Java/TLC", talia::trace::discover(), test);
        let (code, report) = check("own_range", "parity");
        assert_eq!(code, Some(1), "{report:#}");
        assert_eq!(
            report["comparison"]["engines_disagree_count"], 0,
            "{report:#}"
        );
        assert_eq!(jobs(&report, "small").len(), 2, "{report:#}");
        result(&report, "small", "Counterexample", true, "parity");
        let place = "own_range.tal:2:10: x is outside its declared range";
        range_error(&report, "<structural>", place, "parity");
    }
}
