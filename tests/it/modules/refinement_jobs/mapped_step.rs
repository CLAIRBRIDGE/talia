use super::*;
use crate::support;
use serde_json::Value;
use std::process::Command;

mod tool_apalache;
mod tool_tlc;
mod tool_z3;

const FIXTURES: &str = "tests/fixtures/refinement/mapped_step";

fn check(file: &str, engine: &str, extra: &[&str]) -> Value {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", &format!("{FIXTURES}/{file}"), "--engine", engine])
        .args(["--json", "--timeout", "120"])
        .args(extra)
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{file} on {engine}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn job<'a>(report: &'a Value, property: &str, engine: &str) -> &'a Value {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property && job["engine"] == engine)
        .unwrap_or_else(|| panic!("job {property} on {engine}: {report:#}"))
}

fn actual(report: &Value, property: &str, engine: &str) -> String {
    job(report, property, engine)["actual"]
        .as_str()
        .unwrap()
        .to_string()
}

fn trace_actions(report: &Value, property: &str, engine: &str) -> Vec<String> {
    job(report, property, engine)["trace"]["steps"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace for {property} on {engine}: {report:#}"))
        .iter()
        .map(|step| step["action"]["name"].as_str().unwrap().to_string())
        .collect()
}

fn assert_jump_trace(report: &Value, engine: &str) {
    assert_eq!(
        actual(report, "a.by_one", engine),
        "Counterexample",
        "{report:#}"
    );
    let actions = trace_actions(report, "a.by_one", engine);
    assert_eq!(actions.len(), 3, "{report:#}");
    assert!(actions[1].ends_with("inc"), "{actions:?}");
    assert!(actions[2].ends_with("jump"), "{actions:?}");
    let last = &job(report, "a.by_one", engine)["trace"]["steps"][2];
    let change = last["changes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|change| change["path"] == "x")
        .unwrap_or_else(|| panic!("x changes in the last step: {last:#}"));
    assert_eq!(change["before"], 1, "{last:#}");
    assert_eq!(change["after"], 3, "{last:#}");
    assert_eq!(last["mapped"]["a"]["count"], 3, "{last:#}");
}

fn assert_plain(report: &Value, engine: &str, holds: &str) {
    assert_eq!(actual(report, "flips", engine), holds, "{report:#}");
    assert_eq!(
        actual(report, "by_one", engine),
        "Counterexample",
        "{report:#}"
    );
    let actions = trace_actions(report, "by_one", engine);
    assert_eq!(actions.len(), 3, "{report:#}");
    assert!(actions[2].ends_with("pass"), "{actions:?}");
}

#[test]
fn a_mapped_step_invariant_job_checks_a_step_property_and_keeps_the_predicate() {
    let root = std::path::Path::new(FIXTURES);
    let sources = ["counter.tal", "holds.tal"]
        .into_iter()
        .map(|file| {
            let text = std::fs::read_to_string(root.join(file)).unwrap();
            (file.to_string(), text)
        })
        .collect::<BTreeMap<_, _>>();
    let provider = modules::FileMapProvider::new(sources).unwrap();
    let loaded = modules::load(&provider, "holds.tal").unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let operator = "def_a__talia_refinement_frame_by_one";
    let tlc = backend::compile(&checked, "MappedStep").unwrap().artifacts;
    let apalache = backend::compile_apalache(&checked, "MappedStep", Some(4))
        .unwrap()
        .artifacts;
    for artifacts in [&tlc, &apalache] {
        let job = artifacts
            .jobs
            .iter()
            .find(|job| job.property == "a__by_one")
            .unwrap_or_else(|| panic!("{:#?}", artifacts.jobs));
        assert!(job.step);
        assert_eq!(job.checked_operator, operator);
        let line = artifacts
            .source
            .lines()
            .find(|line| line.starts_with("def_a__by_one =="))
            .unwrap_or_else(|| panic!("{}", artifacts.source));
        assert!(
            line.starts_with("def_a__by_one == ((v_x' = ") && line.contains(" \\/ (v_x' = "),
            "{line}"
        );
        assert!(!line.contains("[]["), "{line}");
    }
    let job = tlc.jobs.iter().find(|job| job.property == "a__by_one");
    assert!(
        job.unwrap()
            .config
            .contains(&format!("PROPERTY {operator}\n"))
    );
    let definition = |source: &str| {
        let start = source
            .find(&format!("\n{operator} =="))
            .unwrap_or_else(|| panic!("{operator} in {source}"));
        let text = &source[start + 1..];
        let text = &text[..text.find("\n\n").unwrap_or(text.len())];
        text.split_whitespace().collect::<String>()
    };
    let on_tlc = definition(&tlc.source);
    assert!(
        on_tlc.contains("[][") && on_tlc.contains("]_vars"),
        "{on_tlc}"
    );
    let on_apalache = definition(&apalache.source);
    assert!(!on_apalache.contains("[]["), "{on_apalache}");
    for text in [on_tlc, on_apalache] {
        assert!(text.contains("UNCHANGEDvars"), "{text}");
        assert!(text.contains("(def_a__count)'=def_a__count"), "{text}");
        assert!(text.contains("(def_a__count)'=(def_a__count+1)"), "{text}");
    }
}

#[test]
fn a_mapped_step_invariant_holds_and_fails_on_native() {
    let report = check("holds.tal", "native", &[]);
    assert_eq!(actual(&report, "a.by_one", "native"), "Holds", "{report:#}");
    assert_eq!(actual(&report, "a", "native"), "Holds", "{report:#}");
    assert_jump_trace(&check("fails.tal", "native", &[]), "native");
    assert_plain(&check("plain.tal", "native", &[]), "native", "Holds");
    let report = check("frame.tal", "native", &[]);
    assert_eq!(actual(&report, "a.by_one", "native"), "Holds", "{report:#}");
}
