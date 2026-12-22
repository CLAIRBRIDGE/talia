#![cfg(unix)]

use super::{TempRoot, engine_lock};
use serde_json::Value;
use std::process::{Command, Output};

const TWO_GRAPHS: &str = "param n: Int\nstate x: Int\nstate y: Int\ninit {\n  choose a in 0..n, b in 0..n {\n    x = a\n    y = b\n  }\n}\nstep { next {} }\ninvariant ok { x >= 0 }\nscenario small { n = 10 }\nscenario big { n = 3000 }\nspec main {\n  check ok\n  run small, big\n}\n";

const ONE_EVALUATION: &str = "fn grow(xs: List(Int), n: Int) -> List(Int)\n  decreases n\n{\n  if n <= 0 { xs } else { grow(list.concat(xs, xs), n - 1) }\n}\nstate x: Int\ninit { x = 0 }\nstep { next {} }\ninvariant wide { grow([x], 24).size > 0 }\nspec main {}\n";

fn check(root: &TempRoot, source: &str, limit_mb: &str, extra: &[&str]) -> Output {
    let model = root.0.join("model.tal");
    std::fs::write(&model, source).unwrap();
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", "--engine", "native", "--workers", "1"])
        .args(["--memory-limit", limit_mb, "--timeout", "120"])
        .args(extra)
        .arg(&model)
        .env("XDG_CACHE_HOME", &root.0)
        .output()
        .unwrap()
}

fn text(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn report(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", text(output)))
}

fn job<'a>(report: &'a Value, scenario: &str, property: &str) -> &'a Value {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["scenario"] == scenario && job["property"] == property)
        .unwrap_or_else(|| panic!("no job {scenario}/{property}: {report}"))
}

#[test]
fn the_initial_phase_reads_the_stop_and_the_earlier_graph_keeps_its_verdict() {
    let _guard = engine_lock();
    let root = TempRoot::new();
    let log = root.0.join("engine.jsonl");
    let output = check(
        &root,
        TWO_GRAPHS,
        "64",
        &["--json", "--engine-log", log.to_str().unwrap()],
    );
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    let report = report(&output);
    let small = job(&report, "small", "ok");
    assert_eq!(small["actual"], "Holds", "{small}");
    assert_eq!(small["matched"], true, "{small}");
    assert_eq!(small["states"], 121, "{small}");
    assert_eq!(small["transitions"], 121, "{small}");
    assert!(
        small["error"].is_null() && small["reason"].is_null(),
        "{small}"
    );
    let big = job(&report, "big", "ok");
    assert_eq!(big["actual"], "ToolError", "{big}");
    assert_eq!(big["matched"], false, "{big}");
    assert_eq!(big["states"], 0, "{big}");
    assert_eq!(big["transitions"], 0, "{big}");
    assert_eq!(big["reason"], "memory limit", "{big}");
    let error = big["error"].as_str().unwrap();
    assert!(
        error.starts_with("the run stopped at its memory limit: resident memory ")
            && error.contains("over the limit of 64 MB"),
        "{error}"
    );
    assert!(!error.contains("hard limit"), "{error}");
    let events: Vec<Value> = std::fs::read_to_string(log)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let boundary: Vec<_> = events
        .iter()
        .filter(|e| {
            matches!(
                e["event"].as_str(),
                Some("initial" | "initial_stop" | "search")
            )
        })
        .collect();
    assert_eq!(boundary.len(), 4, "{boundary:?}");
    assert_eq!(boundary[0]["event"], "initial");
    assert_eq!(boundary[0]["scenario"], "small");
    assert_eq!(boundary[0]["states"], 121);
    assert_eq!(boundary[1]["event"], "search");
    assert_eq!(boundary[1]["scenario"], "small");
    assert_eq!(boundary[1]["states"], 121);
    assert_eq!(boundary[2]["event"], "initial_stop");
    assert_eq!(boundary[2]["scenario"], "big");
    assert_eq!(boundary[2]["phase"], "generate");
    assert_eq!(boundary[3]["event"], "search");
    assert_eq!(boundary[3]["scenario"], "big");
    assert_eq!(boundary[3]["states"], 0);
}

#[test]
fn the_last_resort_prints_the_text_report_with_each_job_stopped() {
    let _guard = engine_lock();
    let output = check(&TempRoot::new(), ONE_EVALUATION, "64", &[]);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    let stdout = String::from_utf8_lossy(&output.stdout);
    assert!(stdout.contains("wide"), "{}", text(&output));
    assert!(
        stdout.contains("the run stopped at its memory limit: resident memory "),
        "{}",
        text(&output)
    );
    assert!(
        stdout.contains("did not stop before the hard limit of 128 MB"),
        "{}",
        text(&output)
    );
}
