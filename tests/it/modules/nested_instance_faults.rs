use std::{collections::BTreeMap, path::PathBuf, process::Command};

mod expected;
mod tool_apalache;
mod tool_tlc;

const CASES: [&str; 15] = [
    "f001",
    "f002",
    "f003",
    "f004",
    "f006",
    "f006b",
    "f007",
    "f015",
    "f017",
    "nested_same_name_guard",
    "c01",
    "c02",
    "c04",
    "c10",
    "c10_named_step",
];

const NATIVE: [&str; 4] = ["--engine", "native", "--workers", "1"];
const TLC: [&str; 4] = ["--engine", "tlc", "--workers", "1"];
const APALACHE: [&str; 4] = ["--engine", "apalache", "--length", "3"];

fn generated_name(text: &str) -> bool {
    text.contains("__") || text.contains("Refinement")
}

struct Run {
    exit: i32,
    stderr: String,
    jobs: BTreeMap<String, String>,
}

fn run(case: &str, engine: &[&str]) -> Run {
    let source = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/it/modules/nested_instance_faults/models")
        .join(case);
    let folder =
        crate::support::test_folder("nested_instance_faults").join(format!("{}-{case}", engine[1]));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).unwrap();
    for entry in std::fs::read_dir(&source).unwrap() {
        let path = entry.unwrap().path();
        std::fs::copy(&path, folder.join(path.file_name().unwrap())).unwrap();
    }
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(folder.join("main.tal"))
        .args(engine)
        .args(["--memory-limit", "2048", "--timeout", "60", "--json"])
        .output()
        .unwrap();
    let mut jobs = BTreeMap::new();
    if let Ok(report) = serde_json::from_slice::<serde_json::Value>(&output.stdout) {
        for job in report["jobs"].as_array().into_iter().flatten() {
            jobs.insert(
                job["property"].as_str().unwrap_or("").to_string(),
                job["actual"].as_str().unwrap_or("").to_string(),
            );
        }
    }
    Run {
        exit: output.status.code().unwrap_or(-1),
        stderr: String::from_utf8_lossy(&output.stderr)
            .lines()
            .filter(|line| !line.starts_with("memory:") && !line.starts_with("optimize:"))
            .collect::<Vec<_>>()
            .join("\n"),
        jobs,
    }
}

fn differences(engine: &[&str]) -> Vec<String> {
    case_differences(engine, &CASES)
}

fn case_differences(engine: &[&str], cases: &[&str]) -> Vec<String> {
    let mut differences = Vec::new();
    for &case in cases {
        let run = run(case, engine);
        let mut differ =
            |text: String| differences.push(format!("{case} on {}: {text}", engine[1]));
        if generated_name(&run.stderr) {
            differ(format!("a message names a generated name: {}", run.stderr));
        }
        let Some(expected) = expected::jobs(case) else {
            differ(format!(
                "no expected verdicts; exit {}, jobs {:?}, {}",
                run.exit, run.jobs, run.stderr
            ));
            continue;
        };
        let any_index = |property: &str| {
            let mut text = String::new();
            let mut inside = false;
            for character in property.chars() {
                match character {
                    '[' => {
                        inside = true;
                        text.push_str("[_");
                    }
                    ']' => {
                        inside = false;
                        text.push(']');
                    }
                    _ if inside => {}
                    _ => text.push(character),
                }
            }
            text
        };
        let expected = expected
            .iter()
            .map(|(property, actual)| (any_index(property), *actual))
            .collect::<Vec<_>>();
        let shown = run
            .jobs
            .iter()
            .map(|(property, actual)| {
                let bounded = matches!(engine[1], "apalache" | "symbolic");
                let actual = if bounded && actual == "BoundedHolds" {
                    "Holds"
                } else {
                    actual.as_str()
                };
                (any_index(property), actual)
            })
            .collect::<Vec<_>>();
        if shown != expected {
            differ(format!(
                "jobs {shown:?}, expected {expected:?}: {}",
                run.stderr
            ));
        }
    }
    differences
}

#[test]
fn nested_instance_shapes_load_and_give_their_verdicts_on_native() {
    let differences = differences(&NATIVE);
    assert!(differences.is_empty(), "{}", differences.join("\n"));
}
