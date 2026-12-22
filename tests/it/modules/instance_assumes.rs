use crate::support;

use serde_json::Value;
use std::process::Command;

const FOLDER: &str = "tests/fixtures/modules/instance_assume";

#[derive(Debug)]
struct Job {
    scenario: String,
    actual: String,
    states: Option<u64>,
    error: String,
}

fn run(entry: &str, engine: &str) -> (Option<Vec<Job>>, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            entry,
            "--engine",
            engine,
            "--json",
            "--timeout",
            "120",
        ])
        .args(if engine == "tlc" {
            &["--workers", "2", "--memory-limit", "3000"][..]
        } else {
            &[][..]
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

const HOLDS: [(&str, &str, u64); 6] = [
    ("plain/holds", "main", 3),
    ("maps/holds", "main", 3),
    ("indexed/holds", "main", 9),
    ("nested/holds", "main", 3),
    ("scenario/model", "good", 3),
    ("use_and_inst/holds", "main", 3),
];

const FAILS: [(&str, &str, &str); 8] = [
    (
        "plain/fails",
        "main",
        "inst c at {F}/plain/fails.tal:3:1, then assume limit_positive at cell.tal:3:1",
    ),
    (
        "maps/fails",
        "main",
        "inst c at {F}/maps/fails.tal:12:1, then assume limit_positive at abstract.tal:3:1",
    ),
    (
        "indexed/fails",
        "main",
        "inst cells[0] at {F}/indexed/fails.tal:3:1, then assume limit_positive at cell.tal:3:1",
    ),
    (
        "indexed_enum/fails",
        "main",
        "inst lights[Green] at {F}/indexed_enum/fails.tal:9:1, then assume limit_positive at cell.tal:3:1",
    ),
    (
        "nested/fails",
        "main",
        "inst root at {F}/nested/fails.tal:3:1, then inst leaf at outer.tal:9:1, then assume depth_positive at inner.tal:3:1",
    ),
    (
        "nested/fails_outer",
        "main",
        "inst root at {F}/nested/fails_outer.tal:3:1, then assume width_small at outer.tal:5:1",
    ),
    (
        "scenario/model",
        "bad",
        "inst c at {F}/scenario/model.tal:5:1, then assume limit_positive at cell.tal:3:1",
    ),
    (
        "use_and_inst/fails",
        "main",
        "inst c at {F}/use_and_inst/fails.tal:3:1, then assume limit_positive at cell.tal:5:1",
    ),
];

fn places(text: &str) -> String {
    text.replace("{F}", FOLDER)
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

#[test]
fn true_instance_assumes_keep_the_verdict_and_state_count_on_native() {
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
fn false_instance_assumes_name_the_inst_and_assume_lines_on_native() {
    for (name, scenario, end) in FAILS {
        let entry = path(name);
        let jobs = jobs(&entry, "native");
        for job in of_scenario(&jobs, scenario, &entry) {
            assert_eq!(job.actual, "ToolError", "{entry}: {jobs:#?}");
            assert_eq!(job.states, None, "{entry}: {jobs:#?}");
            assert!(job.error.starts_with("Talia "), "{entry}: {}", job.error);
            assert!(
                job.error
                    .ends_with(&format!(": assumption is false; {}", places(end))),
                "{entry}: {}",
                job.error
            );
        }
    }
}

#[test]
fn indexed_instance_assume_that_fails_for_one_index_only_names_that_index_on_native() {
    let entry = path("indexed/fails");
    let jobs = jobs(&entry, "native");
    assert_eq!(jobs.len(), 1, "{jobs:#?}");
    assert_eq!(jobs[0].actual, "ToolError", "{jobs:#?}");
    assert!(
        jobs[0].error.contains("; inst cells[0] at "),
        "{}",
        jobs[0].error
    );
}

#[test]
fn a_scenario_argument_is_checked_per_scenario_on_native() {
    let entry = path("scenario/model");
    let jobs = jobs(&entry, "native");
    for job in of_scenario(&jobs, "good", &entry) {
        assert_eq!(job.actual, "Holds", "{jobs:#?}");
    }
    for job in of_scenario(&jobs, "bad", &entry) {
        assert_eq!(job.actual, "ToolError", "{jobs:#?}");
    }
}

const ROOT_FALSE: &str = "tests/fixtures/contracts/false_assumption.tal";

mod tool_apalache;
mod tool_tlc;
mod tool_z3;
