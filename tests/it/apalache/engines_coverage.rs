use crate::support;
use serde_json::Value;
use std::process::Command;

type Row = (&'static str, &'static str, bool);

fn have(test: &str, tlc: bool, z3: bool, apalache: bool) -> bool {
    let tlc = !tlc || !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test);
    let z3 = !z3 || !support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test);
    let apalache = !apalache
        || !support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test);
    tlc && z3 && apalache
}

fn run(path: &str, engine: &str, extra: &[&str]) -> Value {
    let scaled = cfg!(all(target_os = "linux", target_arch = "aarch64"))
        && engine == "apalache"
        && path == "tests/self/substitution/recursive_lambda_scaled.tal";
    let timeout = if scaled { "240" } else { "120" };
    let started = scaled.then(std::time::Instant::now);
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", path, "--engine", engine, "--json"])
        .args(support::tla_flag(path))
        .args(["--length", "4", "--timeout", timeout])
        .args(match engine {
            "tlc" => &["--workers", "1", "--memory-limit", "1024"][..],
            "apalache" => &["--memory-limit", "3072"][..],
            _ => &[][..],
        })
        .args(extra)
        .output()
        .unwrap();
    if let Some(started) = started {
        eprintln!(
            "Apalache recursive_lambda_scaled: CLI elapsed {} ms, checker timeout {timeout} s",
            started.elapsed().as_millis()
        );
    }
    support::remove_kept_import(&output.stderr);
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{path} on {engine}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn expected(engine: &str, holds: bool) -> &'static str {
    match (holds, engine) {
        (false, _) => "Counterexample",
        (true, "native" | "tlc") => "Holds",
        (true, _) => "BoundedHolds",
    }
}

fn agree(path: &str, extra: &[&str], engines: &[&str], rows: &[Row]) {
    for engine in engines {
        let report = run(path, engine, extra);
        for (spec, property, holds) in rows {
            let found = report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|job| job["property"] == *property && job["spec"] == *spec)
                .collect::<Vec<_>>();
            assert_eq!(
                found.len(),
                1,
                "{path} {engine} {spec} {property}: {report:#}"
            );
            assert_eq!(
                found[0]["actual"],
                expected(engine, *holds),
                "{path} {engine} {spec} {property}: {report:#}"
            );
        }
    }
}

const ALL: [&str; 4] = ["native", "tlc", "symbolic", "apalache"];

#[test]
fn z3_gives_the_counterexample_for_a_set_as_index_value() {
    let test = "z3_gives_the_counterexample_for_a_set_as_index_value";
    if !have(test, false, true, false) {
        return;
    }
    let rows = [("main", "within", true), ("main", "below", false)];
    let path = "tests/fixtures/instances/index_values/set.tal";
    agree(path, &["--no-assumption-check"], &["symbolic"], &rows);
    let rows = [("main", "below", false)];
    agree(
        "tests/fixtures/coverage/set_keyed_map.tal",
        &[],
        &["symbolic"],
        &rows,
    );
}

const BINDER: &str = r#"state s: Int

init { s = 0 }

step { next { s' = 1 - s } }

fn seen(n: 0..1, g: fn(Int) -> Int) -> Bool
  decreases n
{
  any k in n..n { if n <= 0 { g(0) == 1 } else { seen(n - 1, fn(y) { y + k }) } }
}

invariant ok { seen(1, fn(y) { y }) || s > 5 }

spec main {}
"#;

const REFUSED: &str = r#"state s: Int

init { s = 0 }

step { next { s' = 1 - s } }

fn f(n: 0..1) -> Bool
  decreases n
{
  any k in n..n { if n <= 0 { k == 1 } else { f(n - 1) } }
}

invariant bad { f(1) || s > 5 }

spec main {}
"#;

fn job<'a>(report: &'a Value, property: &str) -> &'a Value {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .unwrap_or_else(|| panic!("{property}: {report:#}"))
}

mod tool_apalache {
    use super::*;

    #[test]
    fn a_step_invariant_has_the_verdicts_of_native_on_every_engine() {
        let test = "a_step_invariant_has_the_verdicts_of_native_on_every_engine";
        if !have(test, true, true, true) {
            return;
        }
        let rows = [("main", "never_down", true), ("main", "small_steps", false)];
        agree(
            "tests/fixtures/coverage/step_invariant.tal",
            &[],
            &ALL,
            &rows,
        );
        let report = run(
            "tests/fixtures/coverage/step_invariant.tal",
            "apalache",
            &[],
        );
        let job = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == "small_steps")
            .unwrap();
        let steps = job["trace"]["steps"].as_array().unwrap();
        let names = steps
            .iter()
            .map(|step| step["action"]["name"].as_str().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(names, ["init", "inc", "jump"], "{report:#}");
    }

    #[test]
    fn an_imported_tla_spec_has_the_verdicts_of_native_on_z3_and_apalache() {
        let test = "an_imported_tla_spec_has_the_verdicts_of_native_on_z3_and_apalache";
        if !have(test, false, true, true) {
            return;
        }
        let cfg = "tests/fixtures/coverage/EngBound.cfg";
        let rows = [("", "safe", true), ("", "small", false)];
        let path = "tests/fixtures/coverage/EngBound.tla";
        for engine in ["native", "symbolic", "apalache"] {
            let report = run(path, engine, &["--cfg", cfg]);
            for (_, property, holds) in rows {
                let job = report["jobs"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|job| job["property"] == property)
                    .unwrap_or_else(|| panic!("{engine} {property}: {report:#}"));
                assert_eq!(
                    job["actual"],
                    expected(engine, holds),
                    "{engine} {property}: {report:#}"
                );
            }
        }
    }

    #[test]
    fn a_symmetric_spec_has_the_verdicts_of_its_plain_twin_on_every_engine() {
        let test = "a_symmetric_spec_has_the_verdicts_of_its_plain_twin_on_every_engine";
        if !have(test, true, true, true) {
            return;
        }
        let rows = [
            ("reduced", "typed", true),
            ("reduced", "synced", false),
            ("plain", "typed", true),
            ("plain", "synced", false),
        ];
        let path = "tests/fixtures/coverage/symmetry.tal";
        agree(path, &[], &ALL, &rows);
        for engine in ALL {
            let report = run(path, engine, &[]);
            for job in report["jobs"].as_array().unwrap() {
                let symmetry = &job["symmetry"];
                let property = &job["property"];
                if job["spec"] != "reduced" || property == "<structural>" {
                    continue;
                }
                assert_eq!(symmetry["group_size"], 6, "{engine} {property}: {report:#}");
                if matches!(engine, "native" | "tlc") {
                    assert!(symmetry["not_applied"].is_null(), "{engine}: {report:#}");
                } else {
                    assert_eq!(symmetry["not_applied"], "engine", "{engine}: {report:#}");
                    assert!(symmetry["orbits"].is_null(), "{engine}: {report:#}");
                }
            }
        }
    }

    #[test]
    fn a_recursive_call_that_changes_a_function_argument_has_the_verdicts_of_native_on_apalache() {
        let test = "a_recursive_call_that_changes_a_function_argument_has_the_verdicts_of_native_on_apalache";
        if !have(test, false, false, true) {
            return;
        }
        for (model, rows) in [
            (
                "recursive_lambda_scaled",
                [("main", "is15", true), ("main", "is5", false)],
            ),
            (
                "recursive_lambda_pattern",
                [("main", "ok", true), ("main", "bad", false)],
            ),
            (
                "recursive_lambda_nested",
                [("main", "ok", true), ("main", "bad", false)],
            ),
        ] {
            let path = format!("tests/self/substitution/{model}.tal");
            agree(&path, &[], &["native", "apalache"], &rows);
        }
    }

    #[test]
    fn enabled_has_the_verdicts_of_native_on_every_engine() {
        let test = "enabled_has_the_verdicts_of_native_on_every_engine";
        if !have(test, true, true, true) {
            return;
        }
        let rows = [
            ("main", "enabled_matches_guard", true),
            ("main", "enabled_with_argument", true),
            ("main", "enabled_choice", true),
            ("main", "always_enabled", false),
        ];
        agree("tests/fixtures/coverage/enabled.tal", &[], &ALL, &rows);
    }

    #[test]
    fn apalache_refuses_the_recursive_lambdas_that_it_cannot_unroll() {
        let test = "apalache_refuses_the_recursive_lambdas_that_it_cannot_unroll";
        if !have(test, false, false, true) {
            return;
        }
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args(["check", "tests/self/substitution/recursive_lambda.tal"])
            .args(["--engine", "apalache", "--length", "4", "--timeout", "120"])
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{text}");
        let place = "recursive_lambda.tal:12:1: recursive function 'walk' is not supported on the Apalache engine yet: the largest starting value of its decreases measure is not fixed by a range, constant, scenario value";
        assert!(text.contains(place), "{text}");
        let folder = crate::support::test_folder("apalache-refusal");
        std::fs::create_dir_all(&folder).unwrap();
        let path = folder.join("recursive_lambda_binder.tal");
        std::fs::write(&path, BINDER).unwrap();
        for (model, error, properties) in [(
            "recursive_lambda_binder",
            "recursive_lambda_binder.tal:10:12: not supported on the Apalache engine yet: a range whose bound is not a constant, in a form where Apalache builds the set",
            ["<structural>", "ok"],
        )] {
            let report = run(path.to_str().unwrap(), "apalache", &[]);
            for property in properties {
                let job = report["jobs"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|job| job["property"] == property)
                    .unwrap_or_else(|| panic!("{model} {property}: {report:#}"));
                assert_eq!(job["actual"], "ToolError", "{model} {property}: {report:#}");
                let text = job["error"].as_str().unwrap_or_default();
                assert!(text.contains(error), "{model} {property}: {report:#}");
            }
        }
    }

    #[test]
    fn an_indexed_instance_with_a_structured_index_value_gives_one_verdict_on_every_engine() {
        let test =
            "an_indexed_instance_with_a_structured_index_value_gives_one_verdict_on_every_engine";
        if !have(test, true, true, true) {
            return;
        }
        for model in ["tuple", "record", "set"] {
            let path = format!("tests/fixtures/instances/index_values/{model}.tal");
            let rows = [("main", "within", true), ("main", "below", false)];
            let engines: &[&str] = if model == "set" {
                &["native", "tlc", "apalache"]
            } else {
                &ALL
            };
            agree(&path, &["--no-assumption-check"], engines, &rows);
        }
    }

    #[test]
    fn generic_and_higher_order_functions_have_the_verdicts_of_native_on_every_engine() {
        let test = "generic_and_higher_order_functions_have_the_verdicts_of_native_on_every_engine";
        if !have(test, true, true, true) {
            return;
        }
        let rows = [
            ("main", "generic_holds", true),
            ("main", "generic_fails", false),
            ("main", "higher_order_fails", false),
        ];
        agree(
            "tests/fixtures/coverage/generic_higher_order.tal",
            &[],
            &ALL,
            &rows,
        );
    }

    #[test]
    fn a_job_with_a_counterexample_on_native_is_a_tool_error_when_apalache_refuses_the_model() {
        let test =
            "a_job_with_a_counterexample_on_native_is_a_tool_error_when_apalache_refuses_the_model";
        if !have(test, false, false, true) {
            return;
        }
        let folder = crate::support::test_folder("apalache-refusal");
        std::fs::create_dir_all(&folder).unwrap();
        let path = folder.join("refused_recursion.tal");
        std::fs::write(&path, REFUSED).unwrap();
        let path = path.to_str().unwrap();
        let native = run(path, "native", &[]);
        assert_eq!(
            job(&native, "bad")["actual"],
            "Counterexample",
            "{native:#}"
        );
        let report = run(path, "apalache", &[]);
        let error = "refused_recursion.tal:10:12: not supported on the Apalache engine yet: a range whose bound is not a constant, in a form where Apalache builds the set";
        for property in ["<structural>", "bad"] {
            let job = job(&report, property);
            assert_eq!(job["actual"], "ToolError", "{property}: {report:#}");
            let text = job["error"].as_str().unwrap_or_default();
            assert!(text.contains(error), "{property}: {report:#}");
        }
    }
}
