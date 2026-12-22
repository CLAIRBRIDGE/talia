use crate::support;
use serde_json::Value;
use std::process::Command;

pub(super) const ENGINES: [&str; 4] = ["native", "tlc", "symbolic", "apalache"];

pub(super) fn tools_available(test: &str) -> bool {
    !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
        && !support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test)
        && !support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test)
}

pub(super) fn check(path: &str, engine: &str) -> Value {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", path, "--engine", engine, "--json"])
        .args(["--length", "3", "--timeout", "120"])
        .args(match engine {
            "tlc" => &["--workers", "1", "--memory-limit", "1024"][..],
            "apalache" => &["--memory-limit", "3072"][..],
            _ => &[][..],
        })
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{path} on {engine}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

pub(super) fn job<'a>(report: &'a Value, property: &str) -> &'a Value {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .unwrap_or_else(|| panic!("job {property}: {report:#}"))
}

pub(super) fn actual(report: &Value, property: &str) -> String {
    job(report, property)["actual"]
        .as_str()
        .unwrap()
        .to_string()
}

fn located_error(report: &Value, property: &str, place: &str) {
    assert_eq!(actual(report, property), "ToolError", "{report:#}");
    let error = job(report, property)["error"].as_str().unwrap_or_default();
    assert!(error.contains(place), "{place}: {report:#}");
}

mod tool_apalache {
    use super::*;

    #[test]
    fn apalache_names_the_steps_of_a_trace_as_native_does() {
        let test = "apalache_names_the_steps_of_a_trace_as_native_does";
        talia::test_tools::require_tool("Apalache", talia::trace::discover_apalache(), test);
        let path = "tests/fixtures/contracts/anonymous_step_counterexample.tal";
        let steps = |report: &Value| {
            job(report, "small")["trace"]["steps"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {report:#}"))
                .iter()
                .map(|step| {
                    (
                        step["action"]["name"].as_str().unwrap().to_string(),
                        step["action"]["source"]["line"].clone(),
                    )
                })
                .collect::<Vec<_>>()
        };
        let native = check(path, "native");
        let apalache = check(path, "apalache");
        assert_eq!(actual(&apalache, "small"), "Counterexample", "{apalache:#}");
        assert_eq!(steps(&native).len(), 3, "{native:#}");
        assert_eq!(steps(&apalache), steps(&native), "{apalache:#}");
    }

    #[test]
    fn indexed_failure_names_agree_on_every_engine_and_in_parity() {
        if !tools_available("indexed_failure_names_agree_on_every_engine_and_in_parity") {
            return;
        }
        for engine in ENGINES.into_iter().chain(["parity", "parity-symbolic"]) {
            let paired = matches!(engine, "parity" | "parity-symbolic");
            let bounded = matches!(engine, "symbolic" | "apalache" | "parity-symbolic");
            for (model, name, expected) in [
                ("assert", "cs[1].ok", "Counterexample"),
                (
                    "reach",
                    "cs[A].three",
                    if bounded {
                        "BoundedUnreachable"
                    } else {
                        "Unreachable"
                    },
                ),
            ] {
                let report = check(
                    &format!("tests/fixtures/indexed_job_names/{model}/main.tal"),
                    engine,
                );
                let jobs = report["jobs"].as_array().unwrap();
                let relevant = jobs
                    .iter()
                    .filter(|job| job["property"] != "<structural>")
                    .collect::<Vec<_>>();
                assert_eq!(
                    relevant.len(),
                    if paired { 2 } else { 1 },
                    "{engine}: {report:#}"
                );
                for job in relevant {
                    assert_eq!(job["property"], name, "{engine}: {report:#}");
                    assert_eq!(job["actual"], expected, "{engine}: {report:#}");
                }
                if engine == "parity" {
                    assert_eq!(
                        report["comparison"]["engines_disagree_count"], 0,
                        "{report:#}"
                    );
                } else if engine == "parity-symbolic" {
                    let summary = &report["comparison"];
                    assert_eq!(summary["definite_count"], jobs.len() / 2, "{report:#}");
                    assert_eq!(summary["inconclusive_count"], 0, "{report:#}");
                }
            }
        }
    }

    #[test]
    fn init_and_value_errors_are_one_located_error_on_every_engine() {
        let test = "init_and_value_errors_are_one_located_error_on_every_engine";
        if !tools_available(test) {
            return;
        }
        for (fixture, place) in [
            (
                "init_empty_choice_allow_deadlock",
                "5:22: choose has no candidates (empty choice)",
            ),
            (
                "init_map_value_division",
                "3:28: division requires a positive divisor",
            ),
            (
                "filter_predicate_division",
                "5:52: division requires a positive divisor",
            ),
            ("init_range_fallback", "3:12: map lookup key is absent"),
            (
                "guard_binder_empty_choice",
                "7:17: choose has no candidates (empty choice)",
            ),
            (
                "constant_zero_divisor",
                "4:12: division requires a positive divisor",
            ),
        ] {
            let path = format!("tests/fixtures/contracts/{fixture}.tal");
            let place = format!("{fixture}.tal:{place}");
            for engine in ENGINES {
                let report = check(&path, engine);
                if engine == "symbolic" && fixture == "init_empty_choice_allow_deadlock" {
                    assert_eq!(actual(&report, "<structural>"), "ToolError", "{report:#}");
                    continue;
                }
                located_error(&report, "<structural>", &place);
            }
        }
    }

    #[test]
    fn a_range_left_is_no_counterexample_of_another_property() {
        let test = "a_range_left_is_no_counterexample_of_another_property";
        if !tools_available(test) {
            return;
        }
        let path = "tests/fixtures/contracts/range_other_property.tal";
        let place = "range_other_property.tal:3:10: x is outside its declared range";
        for engine in ENGINES {
            let report = check(path, engine);
            assert_eq!(actual(&report, "nonneg"), "ToolError", "{report:#}");
            let error = job(&report, "nonneg")["error"].as_str().unwrap_or_default();
            assert!(error.contains(place), "{engine}: {report:#}");
        }
    }

    #[test]
    fn an_indexed_refinement_with_a_step_invariant_agrees_on_every_engine() {
        let test = "an_indexed_refinement_with_a_step_invariant_agrees_on_every_engine";
        if !tools_available(test) {
            return;
        }
        let path = "tests/fixtures/refinement/mapped_step/indexed.tal";
        for engine in ENGINES {
            let report = check(path, engine);
            let holds = if matches!(engine, "native" | "tlc") {
                "Holds"
            } else {
                "BoundedHolds"
            };
            for property in ["<structural>", "a", "each_moved", "each"] {
                assert_eq!(actual(&report, property), holds, "{property}: {report:#}");
            }
        }
    }

    #[test]
    fn nested_lambdas_keep_their_captures_on_apalache() {
        if support::skip_without(
            "Apalache",
            talia::trace::discover_apalache().is_ok(),
            "nested_lambdas_keep_their_captures_on_apalache",
        ) {
            return;
        }
        let report = check("tests/fixtures/contracts/nested_lambda.tal", "apalache");
        for property in ["<structural>", "captures", "no_capture"] {
            assert_eq!(actual(&report, property), "BoundedHolds", "{report:#}");
        }
        assert_eq!(actual(&report, "wrong"), "Counterexample", "{report:#}");
        assert!(!job(&report, "wrong")["trace"].is_null(), "{report:#}");
    }

    #[test]
    fn step_invariant_checks_are_read_on_each_step_on_every_engine() {
        let test = "step_invariant_checks_are_read_on_each_step_on_every_engine";
        if !tools_available(test) {
            return;
        }
        let path = "tests/fixtures/contracts/step_invariant_lookup.tal";
        for engine in ENGINES {
            let report = check(path, engine);
            let holds = if matches!(engine, "native" | "tlc") {
                "Holds"
            } else {
                "BoundedHolds"
            };
            assert_eq!(actual(&report, "<structural>"), holds, "{report:#}");
            assert_eq!(actual(&report, "grows"), holds, "{report:#}");
        }
        let path = "tests/fixtures/contracts/step_invariant_absent_key.tal";
        let place = "step_invariant_absent_key.tal:8:19: map lookup key is absent";
        for engine in ENGINES {
            let report = check(path, engine);
            assert_eq!(actual(&report, "grows"), "ToolError", "{report:#}");
            if engine != "tlc" {
                located_error(&report, "grows", place);
            }
        }
    }
}
