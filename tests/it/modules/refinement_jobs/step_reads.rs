use crate::support;
use serde_json::Value;
use std::collections::BTreeMap;
use std::process::Command;
use talia::{check, modules};

const FIXTURES: &str = "tests/fixtures/step_reads";

const CASES: [(&str, &str, &[&str], &[&str]); 7] = [
    ("mapped.tal", "mapped_twin.tal", &["q_up"], &["jump"]),
    (
        "mapped_pass.tal",
        "mapped_pass_twin.tal",
        &["a.up_one", "q"],
        &["inc", "leap"],
    ),
    (
        "mapped_diff.tal",
        "mapped_diff_twin.tal",
        &["a.up_one", "q"],
        &["drop"],
    ),
    (
        "mapped_indexed.tal",
        "mapped_indexed_twin.tal",
        &["a.up_one", "each", "first"],
        &["inc", "bad"],
    ),
    ("own.tal", "own_twin.tal", &["p", "q", "r"], &["b"]),
    (
        "constrained.tal",
        "constrained_twin.tal",
        &["never_three"],
        &["b", "c"],
    ),
    (
        "temporal.tal",
        "temporal_twin.tal",
        &["enters_one_forever"],
        &[],
    ),
];

fn talia(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(args)
        .output()
        .unwrap()
}

fn check(file: &str, engine: &str, extra: &[&str]) -> Value {
    let path = format!("{FIXTURES}/{file}");
    let mut args = vec!["check", path.as_str(), "--engine", engine];
    args.extend(["--json", "--timeout", "120"]);
    args.extend(extra);
    let output = talia(&args);
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{file} on {engine}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn job<'a>(report: &'a Value, property: &str) -> &'a Value {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .unwrap_or_else(|| panic!("job {property}: {report:#}"))
}

fn trace_actions(job: &Value) -> Vec<String> {
    job["trace"]["steps"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {job:#}"))
        .iter()
        .skip(1)
        .map(|step| step["action"]["name"].as_str().unwrap().to_string())
        .collect()
}

fn each_case(engine: &str, extra: &[&str], holds: &str, temporal: bool) {
    for (model, twin, properties, steps) in CASES {
        if steps.is_empty() && !temporal {
            continue;
        }
        let report = check(model, engine, extra);
        for property in properties {
            let job = job(&report, property);
            assert_eq!(job["actual"], holds, "{model} {property}: {report:#}");
            if !steps.is_empty() && property != &"never_three" {
                assert_eq!(job["step"], true, "{model} {property}: {job:#}");
            }
        }
        let report = check(twin, engine, extra);
        for property in properties {
            let indexed = twin == "mapped_indexed_twin.tal" && property == &"a.up_one";
            let property = if indexed { "a[1].up_one" } else { property };
            let job = job(&report, property);
            assert_eq!(
                job["actual"], "Counterexample",
                "{twin} {property}: {report:#}"
            );
            if !steps.is_empty() {
                let actions = trace_actions(job);
                assert_eq!(actions, *steps, "{twin} {property}: {job:#}");
            }
        }
    }
}

#[test]
fn a_step_invariant_read_by_name_is_checked_on_its_step_on_native() {
    each_case("native", &[], "Holds", true);
}

#[test]
fn a_step_invariant_read_by_name_has_one_verdict_with_each_native_switch_off() {
    let switches = [
        "memo",
        "derived-pair",
        "invariant-memo",
        "check-skip",
        "classification-cache",
        "operand-fusion",
        "guard-cache",
        "write-cache",
        "guard-lease",
        "frontier-values",
        "frontier-order",
    ];
    for switch in switches {
        each_case("native", &["--disable-opt", switch], "Holds", false);
    }
}

#[test]
fn a_step_invariant_read_by_name_is_checked_on_its_step_on_z3() {
    let test = "a_step_invariant_read_by_name_is_checked_on_its_step_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    each_case("symbolic", &["--length", "6"], "BoundedHolds", false);
}

const ERRORS: [(&str, &str, &str, &str); 7] = [
    (
        "error_reach.tal",
        "reach checks states, not steps; p is a step invariant, so a property that reads it is an invariant",
        "reach r { p }",
        "reach r { s }",
    ),
    (
        "error_temporal.tal",
        "temporal properties read a step only in always { eventually { ... } }",
        "always { p }",
        "always { s }",
    ),
    (
        "error_derived.tal",
        "p is a step invariant: it reads the state after the step, so only an invariant or an action constraint can read it",
        "derived d = p",
        "derived d = s",
    ),
    (
        "error_fn.tal",
        "p is a step invariant, and a fn cannot read the state after the step; read p in an invariant",
        "k >= 0 && p",
        "k >= 0 && s",
    ),
    (
        "error_assume.tal",
        "p is a step invariant: it reads the state after the step, so only an invariant or an action constraint can read it",
        "assume reads_p { p }",
        "",
    ),
    (
        "error_require.tal",
        "p is a step invariant: it reads the state after the step, so only an invariant or an action constraint can read it",
        "require p",
        "require s",
    ),
    (
        "error_mapped_reach.tal",
        "reach checks states, not steps; a.up_one is a step invariant, so a property that reads it is an invariant",
        "reach r { a.up_one }",
        "reach r { s }",
    ),
];

fn compile(file: &str, source: String) -> Result<check::Checked, String> {
    let sources = BTreeMap::from([
        (
            "absn.tal".to_string(),
            std::fs::read_to_string(format!("{FIXTURES}/absn.tal")).unwrap(),
        ),
        (file.to_string(), source),
    ]);
    let provider = modules::FileMapProvider::new(sources).unwrap();
    let loaded = modules::load(&provider, file).map_err(|error| error.to_string())?;
    check::check_with_names(loaded.declarations, loaded.names).map_err(|error| error.to_string())
}

#[test]
fn a_step_invariant_read_outside_a_step_is_a_compile_error() {
    for (file, message, read, twin) in ERRORS {
        let source = std::fs::read_to_string(format!("{FIXTURES}/{file}")).unwrap();
        let error = compile(file, source.clone()).err().unwrap_or_default();
        assert!(error.contains(message), "{file}: {error}");
        if !twin.is_empty() {
            assert!(source.contains(read), "{file}");
            let compiled = compile(file, source.replace(read, twin));
            assert!(compiled.is_ok(), "{file} twin: {:?}", compiled.err());
        }
    }
}

#[test]
fn a_step_invariant_read_outside_a_step_has_one_error_on_every_engine() {
    let path = format!("{FIXTURES}/error_reach.tal");
    for engine in ["native", "tlc", "symbolic", "apalache"] {
        let output = talia(&["check", &path, "--engine", engine]);
        assert!(!output.status.success(), "{engine}: {output:?}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains(&format!("{path}:17:11: {}", ERRORS[0].1)),
            "{engine}: {stderr}"
        );
    }
}

mod tool_apalache {
    use super::*;

    #[test]
    fn a_step_invariant_read_by_name_is_checked_on_its_step_on_apalache() {
        let test = "a_step_invariant_read_by_name_is_checked_on_its_step_on_apalache";
        if support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test) {
            return;
        }
        let extra = ["--length", "6", "--memory-limit", "3072"];
        each_case("apalache", &extra, "BoundedHolds", false);
    }
}

mod tool_tlc {
    use super::*;

    #[test]
    fn a_step_invariant_read_by_name_is_checked_on_its_step_on_tlc() {
        let test = "a_step_invariant_read_by_name_is_checked_on_its_step_on_tlc";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        each_case(
            "tlc",
            &["--workers", "1", "--memory-limit", "1024"],
            "Holds",
            true,
        );
    }
}
