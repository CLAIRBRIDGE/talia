#![cfg(unix)]

use serde_json::Value;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static FOLDER_ID: AtomicU64 = AtomicU64::new(0);

const BUDGETS: [(&[&str], &str); 2] = [
    (&["--max-states", "2000"], "the state budget"),
    (&["--max-millis", "1000"], "the time budget"),
];

fn model(order: [&str; 2]) -> String {
    let scenario = |name: &str| {
        let top = if name == "small" { 2 } else { 100_000 };
        format!("scenario {name} {{\n  top = {top}\n}}\n")
    };
    format!(
        "param top: Int\nstate x: Int\nstate y: Int\ninit {{\n  x = 0\n  y = 0\n}}\naction more_x {{\n  require x < top\n  next {{ x' = x + 1 }}\n}}\naction more_y {{\n  require y < top\n  next {{ y' = y + 1 }}\n}}\nstep {{\n  choose {{\n    more_x\n    more_y\n  }}\n}}\ninvariant early {{ x + y < 3 }}\nspec main {{\n  allow Deadlock\n  expect Counterexample for early\n}}\n{}{}",
        scenario(order[0]),
        scenario(order[1])
    )
}

struct Folder(PathBuf);

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

struct Run {
    code: Option<i32>,
    report: Value,
    name: String,
}

impl Run {
    fn early(&self, scenario: &str) -> &Value {
        self.report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == "early" && job["scenario"] == scenario)
            .unwrap_or_else(|| panic!("{}: no early in {scenario}: {}", self.name, self.report))
    }
}

fn run(text: &str, args: &[&str]) -> Run {
    let id = FOLDER_ID.fetch_add(1, Ordering::Relaxed);
    let folder =
        Folder(std::env::temp_dir().join(format!("talia-stop-budget-{}-{id}", std::process::id())));
    let _ = std::fs::remove_dir_all(&folder.0);
    std::fs::create_dir_all(&folder.0).unwrap();
    let path = folder.0.join("model.tal");
    std::fs::write(&path, text).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", "--engine", "native", "--json", "--workers", "2"])
        .args(["--timeout", "120", "--property", "early"])
        .args(args)
        .arg(&path)
        .env("XDG_CACHE_HOME", &folder.0)
        .output()
        .unwrap();
    let name = format!("{args:?}");
    let report = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{name}: {error}: {}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    Run {
        code: output.status.code(),
        report,
        name,
    }
}

fn assert_counterexample(run: &Run, scenario: &str, matched: bool, cause: Option<&str>) {
    let (job, name) = (run.early(scenario), &run.name);
    assert_eq!(job["actual"], "Counterexample", "{name} {scenario}: {job}");
    assert_eq!(job["matched"], matched, "{name} {scenario}: {job}");
    assert!(job["trace"].is_object(), "{name} {scenario}: {job}");
    assert!(job["incomplete"].is_null(), "{name} {scenario}: {job}");
    match cause {
        Some(cause) => {
            assert_eq!(job["reason"], "search stopped", "{name} {scenario}: {job}");
            let error = job["error"].as_str().unwrap_or_default();
            assert!(
                error.contains(&format!("the search stopped at {cause}")),
                "{name} {scenario}: {job}"
            );
        }
        None => {
            assert!(job["reason"].is_null(), "{name} {scenario}: {job}");
            assert!(job["error"].is_null(), "{name} {scenario}: {job}");
        }
    }
}

#[test]
fn a_complete_result_beside_a_budget_stop_is_kept() {
    let text = model(["small", "big"]);
    for (budget, cause) in BUDGETS {
        let run = run(&text, budget);
        assert_eq!(run.code, Some(1), "{}: {}", run.name, run.report);
        assert_counterexample(&run, "small", true, None);
        assert_counterexample(&run, "big", true, Some(cause));
        assert_eq!(run.report["stopped"], cause, "{}: {}", run.name, run.report);
    }
}

#[test]
fn parity_keeps_each_first_event_after_a_budget_stop() {
    let text = model(["small", "big"]);
    for (budget, cause) in BUDGETS {
        let parity = [budget, &["--tlc-parity"]].concat();
        let both = run(&text, &parity);
        assert_counterexample(&both, "small", true, None);
        assert_counterexample(&both, "big", true, Some(cause));
        let alone = run(&text, &[&parity[..], &["--scenario", "big"]].concat());
        assert_counterexample(&alone, "big", true, Some(cause));
    }
}

#[test]
fn the_budget_report_goes_to_a_job_that_did_not_run() {
    let text = model(["big", "small"]);
    for parity in [&[][..], &["--tlc-parity"]] {
        let run = run(&text, &[&["--max-states", "2000"][..], parity].concat());
        assert_eq!(run.code, Some(1), "{}: {}", run.name, run.report);
        assert_counterexample(&run, "big", true, Some("the state budget"));
        let job = run.early("small");
        assert_eq!(job["actual"], "NotChecked", "{}: {job}", run.name);
        assert_eq!(job["reason"], "budget exhausted", "{}: {job}", run.name);
        assert_eq!(
            job["incomplete"]["budget"], "max_states",
            "{}: {job}",
            run.name
        );
        assert!(job["matched"].is_null(), "{}: {job}", run.name);
    }
}

fn fixture(model: &str, args: &[&str]) -> (Option<i32>, Value, String) {
    let id = FOLDER_ID.fetch_add(1, Ordering::Relaxed);
    let folder =
        Folder(std::env::temp_dir().join(format!("talia-stop-own-{}-{id}", std::process::id())));
    let _ = std::fs::remove_dir_all(&folder.0);
    std::fs::create_dir_all(&folder.0).unwrap();
    let run = |json: bool| {
        Command::new(env!("CARGO_BIN_EXE_talia"))
            .current_dir(env!("CARGO_MANIFEST_DIR"))
            .args(["check", model, "--engine", "native", "--workers", "2"])
            .args(["--timeout", "120"])
            .args(json.then_some("--json"))
            .args(args)
            .env("XDG_CACHE_HOME", &folder.0)
            .output()
            .unwrap()
    };
    let output = run(true);
    let report = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{model} {args:?}: {error}"));
    let human = String::from_utf8_lossy(&run(false).stdout).into_owned();
    (output.status.code(), report, human)
}

fn job<'a>(report: &'a Value, property: &str) -> &'a Value {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .unwrap_or_else(|| panic!("no {property}: {report}"))
}

const LATE: &str = "tests/fixtures/always-stop/late.tal";
const WITNESS: &str = "tests/fixtures/apalache-fixed-keys/int_keys.tal";

#[test]
fn a_found_expected_result_has_one_matched_alone_and_beside_an_unfinished_job() {
    let cases = [
        (LATE, "small_i", "Counterexample", "100"),
        (WITNESS, "two", "Witness", "10000"),
    ];
    for (model, property, actual, states) in cases {
        let beside = fixture(model, &["--max-states", states]);
        let alone = fixture(model, &["--max-states", states, "--property", property]);
        for (name, (code, report, human)) in [("beside", beside), ("alone", alone)] {
            let found = job(&report, property);
            assert_eq!(found["actual"], actual, "{model} {name}: {found}");
            assert_eq!(found["matched"], true, "{model} {name}: {found}");
            assert_eq!(found["reason"], "search stopped", "{model} {name}: {found}");
            assert_eq!(code, Some(1), "{model} {name}: {report}");
            assert_eq!(report["stopped"], "the state budget", "{model} {name}");
            assert!(
                human
                    .trim_end()
                    .ends_with("The search stopped at the state budget; the run does not pass."),
                "{model} {name}: {human}"
            );
        }
    }
}

#[test]
fn the_stopped_field_names_the_stop_and_is_absent_when_nothing_stopped() {
    let stopped = [
        (
            "tests/fixtures/report-graph/move_limit_violation.tal",
            "8000",
        ),
        (LATE, "100"),
        (WITNESS, "10000"),
        ("tests/fixtures/stop-path/safety_only.tal", "50"),
    ];
    for (model, states) in stopped {
        let (code, report, _) = fixture(model, &["--max-states", states]);
        assert_eq!(code, Some(1), "{model}: {report}");
        assert_eq!(report["stopped"], "the state budget", "{model}: {report}");
    }
    let (code, report, human) = fixture("tests/fixtures/stop-path/safety_only.tal", &[]);
    assert_eq!(code, Some(0), "{report}");
    assert!(report.get("stopped").is_none(), "{report}");
    assert!(!human.contains("The search stopped"), "{human}");
    let millis = run(&model(["small", "big"]), &["--max-millis", "1000"]);
    assert_eq!(
        millis.report["stopped"], "the time budget",
        "{}",
        millis.report
    );
}

#[test]
fn under_tlc_parity_the_stopped_field_is_written_and_the_exit_keeps_its_rule() {
    let text = model(["small", "big"]);
    let run = run(&text, &["--max-states", "2000", "--tlc-parity"]);
    assert_eq!(run.code, Some(0), "{}", run.report);
    assert_counterexample(&run, "big", true, Some("the state budget"));
    assert_eq!(run.report["stopped"], "the state budget", "{}", run.report);
}
