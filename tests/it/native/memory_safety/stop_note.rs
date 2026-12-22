#![cfg(unix)]

use super::{TempRoot, engine_lock};
use serde_json::Value;
use std::process::Command;

const WIDE: &str = "tests/fixtures/observe/stop_wide.tal";
const NAMES: &str = "tests/fixtures/observe/stop_names/model.tal";
const ROWS: &str = "tests/fixtures/observe/stop_wide_rows.tal";

const LIMIT_MB: usize = 128;
const AFTER_SPILL_HEADROOM_MB: usize = 40;
const NAMES_LIMIT_MB: usize = 64;

fn idle_resident_mb() -> usize {
    static IDLE: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *IDLE.get_or_init(|| {
        let root = TempRoot::new();
        let log = root.0.join("idle.jsonl");
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args(["check", "examples/public/ports/DieHard/model.tal"])
            .args(["--engine", "native", "--workers", "1", "--exact", "--json"])
            .arg("--engine-log")
            .arg(&log)
            .env("XDG_CACHE_HOME", &root.0)
            .output()
            .unwrap();
        assert!(
            output.status.code().is_some_and(|code| code <= 1),
            "{output:?}"
        );
        let text = std::fs::read_to_string(&log).unwrap();
        let resident = text
            .lines()
            .map(|line| serde_json::from_str::<Value>(line).unwrap())
            .find(|event| event["event"] == "memory")
            .and_then(|event| event["resident"].as_u64())
            .expect("a memory event of the idle run");
        usize::try_from(resident >> 20).unwrap()
    })
}

fn stop_errors(model: &str, spill_at: &str, workers: &str, limit_mb: usize) -> Vec<String> {
    let root = TempRoot::new();
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", model, "--engine", "native", "--workers", workers])
        .args([
            "--memory-limit",
            &limit_mb.to_string(),
            "--timeout",
            "120",
            "--json",
        ])
        .arg("--exact")
        .env("XDG_CACHE_HOME", &root.0)
        .env("TALIA_TEST_SPILL_AT_STATES", spill_at)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let report: Value =
        serde_json::from_str(&text).unwrap_or_else(|error| panic!("{error}: {text}"));
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| {
            assert_eq!(job["reason"], "memory limit", "{job}");
            job["error"].as_str().unwrap().to_string()
        })
        .collect()
}

#[test]
fn a_stop_after_a_spill_says_what_had_moved_to_disk() {
    let _guard = engine_lock();
    let limit = idle_resident_mb() + AFTER_SPILL_HEADROOM_MB;
    for error in stop_errors(WIDE, "1000", "1", limit) {
        assert!(
            error.contains(&format!("is over the limit of {limit} MB")),
            "{error}"
        );
        assert!(error.contains(". At the stop the search held "), "{error}");
        assert!(
            error.contains("on disk: the state table") && !error.contains("moves nothing else"),
            "{error}"
        );
        assert!(
            error.contains("Estimated payload in memory: visited set "),
            "{error}"
        );
    }
}

#[test]
fn a_stop_before_any_spill_says_that_the_state_table_was_in_memory() {
    let _guard = engine_lock();
    for error in stop_errors(WIDE, "1000000000000", "1", LIMIT_MB) {
        assert!(error.contains(". At the stop the search held "), "{error}");
        assert!(
            error.contains("nothing had moved to disk: no decision to spill came before the limit"),
            "{error}"
        );
        assert!(
            error.contains("Estimated payload in memory: state table "),
            "{error}"
        );
        assert!(error.contains("visited set "), "{error}");
    }
}

#[test]
fn the_words_of_a_memory_stop_keep_their_form_when_the_model_has_a_name_like_them() {
    let _guard = engine_lock();
    let errors = stop_errors(NAMES, "1000", "2", NAMES_LIMIT_MB);
    assert_eq!(errors.len(), 2, "{errors:?}");
    for error in errors {
        assert!(
            error.starts_with("the run stopped at its memory limit: resident memory "),
            "{error}"
        );
        assert!(
            error.contains(&format!(
                "is over the limit of {NAMES_LIMIT_MB} MB; raise --memory-limit"
            )),
            "{error}"
        );
        assert!(error.contains(". At the stop the search held "), "{error}");
        assert!(!error.contains("hard limit"), "{error}");
        assert!(!error.contains("model.limit"), "{error}");
    }
}

#[test]
fn a_memory_stop_names_the_state_rows_in_slabs() {
    let _guard = engine_lock();
    for error in stop_errors(ROWS, "1000000000000", "1", LIMIT_MB) {
        assert!(error.contains(". At the stop the search held "), "{error}");
        assert!(error.contains("state rows in slabs "), "{error}");
    }
}
