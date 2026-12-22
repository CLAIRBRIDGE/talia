use super::engines::{ENGINES, actual, check, job, tools_available};
use crate::support;
use serde_json::Value;
use std::process::Command;

fn holds(engine: &str) -> &'static str {
    if matches!(engine, "native" | "tlc") {
        "Holds"
    } else {
        "BoundedHolds"
    }
}

fn located(report: &Value, property: &str, place: &str, engine: &str) {
    assert_eq!(
        actual(report, property),
        "ToolError",
        "{engine}: {report:#}"
    );
    let error = job(report, property)["error"].as_str().unwrap_or_default();
    assert!(error.contains(place), "{engine}: {place}: {report:#}");
}

fn contract(name: &str) -> String {
    format!("tests/fixtures/contracts/{name}.tal")
}

#[test]
fn apalache_refuses_a_deep_unroll_before_looking_for_the_tool() {
    let model = contract("recursion_down_apalache_limit");
    let output = check_without_apalache(&model, "3072");
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{error}");
    assert!(
        error.contains(
            "recursion_down_apalache_limit.tal:1:1: Apalache recursion unroll depth for 'down' is 2000; the limit is 100 with a 1536 MiB Apalache heap. Use --engine native or reduce the starting bound."
        ),
        "{error}"
    );
    let report = check(&model, "native");
    assert_eq!(actual(&report, "ok"), "Holds", "{report:#}");
}

#[test]
fn the_apalache_unroll_limit_uses_the_heap_budget() {
    let model = contract("recursion_down_apalache_budget");
    let small = check_without_apalache(&model, "2048");
    let error = String::from_utf8_lossy(&small.stderr);
    assert!(
        error.contains("the limit is 64 with a 1024 MiB Apalache heap"),
        "{error}"
    );
    let large = check_without_apalache(&model, "3072");
    let report: Value = serde_json::from_slice(&large.stdout)
        .unwrap_or_else(|_| panic!("{}", String::from_utf8_lossy(&large.stderr)));
    let error = job(&report, "ok")["error"].as_str().unwrap_or_default();
    assert!(error.contains("Apalache binary not found"), "{report:#}");
}

fn check_without_apalache(model: &str, total_mib: &str) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", model, "--engine", "apalache", "--json"])
        .args(["--memory-limit", total_mib])
        .env(
            "TALIA_APALACHE",
            "tests/fixtures/contracts/no-apalache-binary",
        )
        .output()
        .unwrap()
}

mod tool_apalache {
    use super::*;

    #[test]
    fn recursive_contract_errors_are_the_errors_of_native_on_every_engine() {
        let test = "recursive_contract_errors_are_the_errors_of_native_on_every_engine";
        if !tools_available(test) {
            return;
        }
        for (fixture, property, place) in [
            (
                "recursion_negative_measure",
                "<structural>",
                "6:27: recursive call to 'f' has a negative decreases measure",
            ),
            (
                "recursion_shrink_below_zero",
                "<structural>",
                "4:27: recursive call to 'f' does not structurally shrink parameter 'n'",
            ),
            (
                "recursion_shrink_after_step",
                "p",
                "3:26: recursive call to 'f' does not structurally shrink parameter 'n'",
            ),
            (
                "recursion_rest_of_empty",
                "<structural>",
                "4:42: list.rest requires a non-empty list",
            ),
            (
                "recursion_unrolled_argument_range",
                "<structural>",
                "6:41: n is outside its declared range",
            ),
        ] {
            let place = format!("{fixture}.tal:{place}");
            for engine in ENGINES {
                let report = check(&contract(fixture), engine);
                located(&report, property, &place, engine);
            }
        }
    }

    #[test]
    fn recursive_contract_twins_hold_on_every_engine() {
        if !tools_available("recursive_contract_twins_hold_on_every_engine") {
            return;
        }
        for engine in ENGINES {
            let report = check(&contract("recursion_contract_twins_hold"), engine);
            for property in [
                "<structural>",
                "unreached_measure",
                "unreached_shrink",
                "unreached_rest",
                "valid_requires",
                "valid_shrink",
                "valid_list",
                "valid_set",
            ] {
                assert_eq!(actual(&report, property), holds(engine), "{report:#}");
            }
        }
    }

    #[test]
    fn apalache_checks_recursive_generic_lists_at_each_element_type() {
        if crate::support::skip_without(
            "Apalache",
            talia::trace::discover_apalache().is_ok(),
            "apalache_checks_recursive_generic_lists_at_each_element_type",
        ) {
            return;
        }
        let report = check(&contract("recursive_generic_list"), "apalache");
        for property in ["<structural>", "one_type", "two_types"] {
            assert_eq!(actual(&report, property), "BoundedHolds", "{report:#}");
        }
        assert_eq!(actual(&report, "wrong"), "Counterexample", "{report:#}");
        assert!(!job(&report, "wrong")["trace"].is_null(), "{report:#}");
    }

    #[test]
    fn apalache_still_checks_a_small_unroll() {
        if support::skip_without(
            "Apalache",
            talia::trace::discover_apalache().is_ok(),
            "apalache_still_checks_a_small_unroll",
        ) {
            return;
        }
        let report = check(&contract("recursion_down_apalache_small"), "apalache");
        assert_eq!(actual(&report, "ok"), "BoundedHolds", "{report:#}");
    }

    #[test]
    fn an_unroll_bound_covers_every_scenario_value_on_every_engine() {
        let test = "an_unroll_bound_covers_every_scenario_value_on_every_engine";
        if !tools_available(test) {
            return;
        }
        for fixture in [
            "recursion_bound_falling_measure",
            "recursion_bound_falling_argument",
            "recursion_bound_falling_abs",
            "recursion_bound_falling_structural",
            "recursion_bound_falling_range",
        ] {
            for engine in ENGINES {
                let report = check(&contract(fixture), engine);
                let jobs = report["jobs"].as_array().unwrap();
                assert_eq!(jobs.len(), 4, "{fixture} {engine}: {report:#}");
                for job in jobs {
                    assert_eq!(
                        job["actual"],
                        holds(engine),
                        "{fixture} {engine}: {report:#}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_constant_that_apalache_folds_is_an_error_only_where_a_state_reaches_it() {
        let test = "a_constant_that_apalache_folds_is_an_error_only_where_a_state_reaches_it";
        if !tools_available(test) {
            return;
        }
        for (fixture, place) in [
            (
                "apalache_fold_power",
                "6:27: power requires a non-negative exponent",
            ),
            (
                "apalache_fold_divisor",
                "6:15: division requires a positive divisor",
            ),
        ] {
            let place = format!("{fixture}.tal:{place}");
            for engine in ENGINES {
                let report = check(&contract(fixture), engine);
                located(&report, "p", &place, engine);
            }
        }
        for engine in ENGINES {
            let report = check(&contract("apalache_fold_unreached_holds"), engine);
            for property in [
                "<structural>",
                "power",
                "int_pow",
                "division",
                "modulo",
                "valid_power",
            ] {
                assert_eq!(actual(&report, property), holds(engine), "{report:#}");
            }
        }
    }
}
