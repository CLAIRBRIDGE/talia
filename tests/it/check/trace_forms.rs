use crate::support;
use serde_json::Value;
use std::process::Command;

const FORCED_CALL: &str = "tests/fixtures/trace_forms/forced_call.tal";
const FORMS: &str = "tests/fixtures/trace_forms/forms.tal";
const NESTED: &str = "tests/fixtures/trace_forms/nested.tal";
const ORDER: &str = "tests/fixtures/trace_forms/order.tal";
const OWN_ORDER: &str = "tests/fixtures/trace_forms/own_order.tal";
const TWO_LEVELS: &str = "tests/fixtures/trace_forms/two_levels.tal";

fn expected_call(path: &str, after: &Value) -> String {
    let fixed = match path {
        "a.count[W1]" => "a[W1].bump(1)",
        "a.count[W2]" => "a[W2].bump(1)",
        "r.count[1]" => "r[1].bump(1)",
        "r.count[2]" => "r[2].bump(1)",
        "p.count" => "p.bump(2)",
        "y" => "pick",
        "n.b.count[1]" => "n.b[1].bump(3)",
        "n.b.count[2]" => "n.b[2].bump(3)",
        "m.b.count[1]" => "m[1].b.bump(3)",
        "m.b.count[2]" => "m[2].b.bump(3)",
        "x" => return format!("set({after})"),
        "c.count[1]" => "c[1].bump(1)",
        "c.count[2]" => "c[2].bump(1)",
        "a" if after == 1 => "alpha",
        "a" if after == 2 => "charlie",
        "b" => "bravo",
        "d" => return format!("charlie({after})"),
        "e" => "delta",
        "f" => "foxtrot",
        "n.b.count[1][1]" => "n[1].b[1].bump(3)",
        "n.b.count[1][2]" => "n[1].b[2].bump(3)",
        "n.b.count[2][1]" => "n[2].b[1].bump(3)",
        "n.b.count[2][2]" => "n[2].b[2].bump(3)",
        other => panic!("no step changes {other}"),
    };
    fixed.to_string()
}

fn check_steps(model: &str, engine: &str, extra: &[&str]) -> usize {
    let run = |json: bool| {
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args(["check", model, "--engine", engine, "--color", "never"])
            .args(json.then_some("--json"))
            .args(extra)
            .output()
            .unwrap();
        String::from_utf8_lossy(&output.stdout).into_owned()
    };
    let json: Value = serde_json::from_str(&run(true))
        .unwrap_or_else(|error| panic!("{model} {engine}: {error}: {}", run(true)));
    let text = run(false);
    let mut checked = 0;
    for job in json["jobs"].as_array().unwrap() {
        let Some(steps) = job["trace"]["steps"].as_array() else {
            continue;
        };
        for step in &steps[1..] {
            let action = &step["action"];
            let changes = step["changes"].as_array().unwrap();
            let call = action["call"].as_str().unwrap();
            if changes.is_empty() {
                assert_eq!(call, "stutter", "{model} {engine}: {step}");
                continue;
            }
            assert_eq!(changes.len(), 1, "{model} {engine}: {step}");
            let path = changes[0]["path"].as_str().unwrap();
            let expected = expected_call(path, &changes[0]["after"]);
            assert_eq!(
                call, expected,
                "{model} {engine} {}: {step}",
                job["property"]
            );
            assert!(
                text.contains(&format!(" {} {expected} (", step["index"])),
                "{model} {engine}: no step {expected}:\n{text}"
            );
            assert!(action.get("arguments_known").is_none(), "{step}");
            checked += 1;
        }
    }
    assert!(
        !json.to_string().contains("$index_"),
        "{model} {engine}: {json}"
    );
    assert!(!text.contains("$index_"), "{model} {engine}:\n{text}");
    checked
}

fn check_engine(engine: &str, extra: &[&str]) {
    assert!(check_steps(FORMS, engine, extra) >= 5, "{engine}");
    assert!(check_steps(NESTED, engine, extra) >= 2, "{engine}");
    assert!(check_steps(ORDER, engine, extra) >= 9, "{engine}");
    assert!(check_steps(OWN_ORDER, engine, extra) >= 3, "{engine}");
    assert!(check_steps(TWO_LEVELS, engine, extra) >= 2, "{engine}");
}

#[test]
fn trace_step_text_is_the_call_with_instance_indices_on_native() {
    check_engine("native", &[]);
}

#[test]
fn trace_step_text_is_the_call_with_instance_indices_on_z3() {
    let test = "trace_step_text_is_the_call_with_instance_indices_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    check_engine("symbolic", &["--length", "3"]);
}

fn two_levels_verdicts(engine: &str, extra: &[&str], holds: &str) -> Option<u64> {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", TWO_LEVELS, "--engine", engine, "--json"])
        .args(extra)
        .output()
        .unwrap();
    let json: Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{engine}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    let job = |property: &str| {
        json["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == property)
            .unwrap_or_else(|| panic!("{engine}: no job {property}: {json:#}"))
            .clone()
    };
    assert_eq!(job("bounded")["actual"], holds, "{engine}: {json:#}");
    for property in ["one_two", "two_one"] {
        assert_eq!(
            job(property)["actual"],
            "Counterexample",
            "{engine}: {json:#}"
        );
    }
    job("bounded")["states"].as_u64()
}

mod tool_apalache {
    use super::*;

    #[test]
    fn an_apalache_step_of_two_actions_has_no_name() {
        let test = "an_apalache_step_of_two_actions_has_no_name";
        if support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test) {
            return;
        }
        let model = "tests/fixtures/trace_forms/same_step.tal";
        let run = |json: bool| {
            let output = Command::new(env!("CARGO_BIN_EXE_talia"))
                .args(["check", model, "--engine", "apalache", "--color", "never"])
                .args(["--length", "1"])
                .args(json.then_some("--json"))
                .output()
                .unwrap();
            String::from_utf8_lossy(&output.stdout).into_owned()
        };
        let json: Value = serde_json::from_str(&run(true)).unwrap();
        let job = &json["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == "small")
            .unwrap();
        assert_eq!(job["actual"], "Counterexample", "{job}");
        let action = &job["trace"]["steps"][1]["action"];
        assert_eq!(action["name"], "", "{action}");
        assert_eq!(action["call"], "", "{action}");
        assert_eq!(action["name_known"], false, "{action}");
        let text = run(false);
        assert!(text.contains("  1 (action not known)\n"), "{text}");
    }

    #[test]
    fn trace_step_text_is_the_call_with_instance_indices_on_apalache() {
        let test = "trace_step_text_is_the_call_with_instance_indices_on_apalache";
        if support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test) {
            return;
        }
        check_engine("apalache", &["--length", "3"]);
    }
}

mod tool_tlc {
    use super::*;

    #[test]
    fn two_indexed_instance_levels_check_on_native_tlc_and_z3() {
        let test = "two_indexed_instance_levels_check_on_native_tlc_and_z3";
        let native = two_levels_verdicts("native", &[], "Holds");
        assert!(native.is_some());
        if !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            let tlc = two_levels_verdicts("tlc", &["--workers", "1"], "Holds");
            assert_eq!(tlc, native);
        }
        if !support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
            two_levels_verdicts("symbolic", &["--length", "4"], "BoundedHolds");
        }
    }

    #[test]
    fn a_tlc_step_of_a_forced_call_has_its_name_and_replays() {
        let test = "a_tlc_step_of_a_forced_call_has_its_name_and_replays";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args(["check", FORCED_CALL, "--engine", "tlc", "--strict-tla"])
            .args(["--workers", "1", "--json"])
            .output()
            .unwrap();
        let json: Value = serde_json::from_slice(&output.stdout).unwrap();
        let job = json["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == "zero")
            .unwrap();
        assert_eq!(job["actual"], "Counterexample", "{job}");
        assert_eq!(job["replay"]["checked"], true, "{job}");
        assert_eq!(
            job["trace"]["steps"][1]["action"]["call"], "keep(5)",
            "{job}"
        );
    }

    #[test]
    fn a_tlc_step_of_a_helper_with_a_next_branch_replays() {
        let test = "a_tlc_step_of_a_helper_with_a_next_branch_replays";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args(["check", "tests/fixtures/trace_forms/mixed_helper.tal"])
            .args(["--engine", "tlc", "--workers", "1", "--json"])
            .output()
            .unwrap();
        let json: Value = serde_json::from_slice(&output.stdout).unwrap();
        let job = json["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == "low")
            .unwrap();
        assert_eq!(job["actual"], "Counterexample", "{job}");
        assert_eq!(job["replay"]["checked"], true, "{job}");
    }

    #[test]
    fn trace_step_text_is_the_call_with_instance_indices_on_tlc() {
        let test = "trace_step_text_is_the_call_with_instance_indices_on_tlc";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        check_engine("tlc", &["--workers", "1"]);
    }
}
