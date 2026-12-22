use crate::support;

use serde_json::Value;
use std::process::Command;

const FOLDER: &str = "tests/fixtures/modules/instance_param";

#[derive(Debug)]
struct Job {
    property: String,
    scenario: String,
    actual: String,
    states: Option<u64>,
    error: String,
}

fn run(entry: &str, engine: &str) -> (Option<Vec<Job>>, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", entry, "--engine", engine, "--json"])
        .args(["--timeout", "120"])
        .args(match engine {
            "tlc" => &["--workers", "2", "--memory-limit", "3000"][..],
            "symbolic" | "apalache" => &["--length", "4"][..],
            _ => &[][..],
        })
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let Ok(report) = serde_json::from_slice::<Value>(&output.stdout) else {
        return (None, text);
    };
    let jobs = report["jobs"].as_array().map(|jobs| {
        jobs.iter()
            .map(|job| Job {
                property: job["property"].as_str().unwrap_or_default().to_string(),
                scenario: job["scenario"].as_str().unwrap_or_default().to_string(),
                actual: job["actual"].as_str().unwrap_or_default().to_string(),
                states: job["states"].as_u64(),
                error: job["error"].as_str().unwrap_or_default().to_string(),
            })
            .collect()
    });
    (jobs, text)
}

fn jobs(entry: &str, engine: &str) -> Vec<Job> {
    let (jobs, text) = run(entry, engine);
    jobs.unwrap_or_else(|| panic!("{entry} on {engine}: no report\n{text}"))
}

fn path(name: &str) -> String {
    format!("{FOLDER}/{name}.tal")
}

fn of_scenario<'a>(jobs: &'a [Job], scenario: &str, entry: &str) -> Vec<&'a Job> {
    let found = jobs
        .iter()
        .filter(|job| job.scenario == scenario)
        .collect::<Vec<_>>();
    assert!(
        !found.is_empty(),
        "{entry}: no job of {scenario}: {jobs:#?}"
    );
    found
}

const HOLDS: [(&str, &str, u64); 6] = [
    ("plain/holds", "main", 3),
    ("maps/holds", "main", 3),
    ("indexed/holds", "main", 6),
    ("nested/holds", "main", 3),
    ("scenario/model", "good", 3),
    ("set/holds", "main", 2),
];

const FAILS: [(&str, &str, &str, &str); 6] = [
    ("plain/fails", "main", "{F}/plain/fails.tal:3:23", "limit"),
    ("maps/fails", "main", "{F}/maps/fails.tal:12:27", "limit"),
    (
        "indexed/fails",
        "main",
        "cell.tal[{F}/indexed/fails.tal::cells]:1:14",
        "limit",
    ),
    ("nested/fails", "main", "{F}/nested/fails.tal:3:27", "limit"),
    (
        "scenario/model",
        "bad",
        "{F}/scenario/model.tal:5:23",
        "limit",
    ),
    ("set/fails", "main", "{F}/set/fails.tal:3:24", "limits"),
];

const TYPES: [(&str, &str); 3] = [
    (
        "types/flag",
        "{F}/types/flag.tal:3:27: incompatible types: Bool and Int",
    ),
    (
        "types/limit",
        "{F}/types/limit.tal:3:29: incompatible types: Int and Bool",
    ),
    (
        "types/limit_guard",
        "{F}/types/limit_guard.tal:2:26: incompatible types: Int and Bool",
    ),
];

fn is_range_error(error: &str, place: &str, parameter: &str) -> bool {
    error
        == format!(
            "Talia {}: {parameter} is outside its declared range",
            place.replace("{F}", FOLDER)
        )
}

#[test]
fn an_argument_outside_the_range_of_its_param_is_the_scenario_error_on_native() {
    for (name, scenario, place, parameter) in FAILS {
        let entry = path(name);
        let jobs = jobs(&entry, "native");
        for job in of_scenario(&jobs, scenario, &entry) {
            assert_eq!(
                (job.actual.as_str(), job.states),
                ("ToolError", None),
                "{entry}: {jobs:#?}"
            );
            assert!(
                is_range_error(&job.error, place, parameter),
                "{entry}: {}",
                job.error
            );
        }
    }
    for (name, scenario, states) in HOLDS {
        let entry = path(name);
        let jobs = jobs(&entry, "native");
        for job in of_scenario(&jobs, scenario, &entry) {
            assert_eq!(
                (job.actual.as_str(), job.states),
                ("Holds", Some(states)),
                "{entry}: {jobs:#?}"
            );
        }
    }
}

#[test]
fn an_argument_of_another_type_than_its_param_is_a_compile_error_at_the_argument() {
    for (name, expected) in TYPES {
        let entry = path(name);
        let (jobs, text) = run(&entry, "native");
        assert!(jobs.is_none(), "{entry}: {jobs:#?}");
        let expected = expected.replace("{F}", FOLDER);
        assert!(text.contains(&expected), "{entry}: {text}");
    }
}

#[test]
fn the_scalar_certificate_refuses_a_ranged_param_under_inst() {
    let entry = path("certify/model");
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", &entry, "--certify-translation"])
        .env("TALIA_LEAN", "/definitely/missing/lean")
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{text}");
    assert!(
        text.contains("certification requires the scalar-update subset"),
        "{text}"
    );
    for instance in ["left", "right"] {
        assert!(
            text.contains(&format!(
                "ranged.tal[{entry}::{instance}]:1:14: assumption declaration `{instance}.limit$param_check`"
            )),
            "{text}"
        );
    }
    assert!(!text.contains("cannot run Lean"), "{text}");
    let jobs = jobs(&entry, "native");
    assert!(
        jobs.iter().all(|job| job.actual == "Holds"),
        "{entry}: {jobs:#?}"
    );
}

mod tool_apalache;
mod tool_tlc;
mod tool_z3;
