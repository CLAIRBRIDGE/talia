use serde_json::Value;
use std::process::Command;

const WIDE: &str = "tests/fixtures/observe/stop_wide.tal";

fn run(ratio: &str) -> (Value, Vec<Value>) {
    let folder =
        std::env::temp_dir().join(format!("talia-eviction-{}-{ratio}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).unwrap();
    let log = folder.join("engine.jsonl");
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            WIDE,
            "--engine",
            "native",
            "--exact",
            "--workers",
            "4",
        ])
        .args([
            "--memory-limit",
            if cfg!(target_os = "macos") {
                "704"
            } else {
                "256"
            },
            "--eviction-threshold",
            ratio,
            "--json",
        ])
        .arg("--engine-log")
        .arg(&log)
        .env("XDG_CACHE_HOME", &folder)
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(&output.stdout).expect("a JSON report");
    let events = std::fs::read_to_string(&log)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let _ = std::fs::remove_dir_all(&folder);
    (report, events)
}

fn first_spill(events: &[Value]) -> Option<u64> {
    events
        .iter()
        .find(|event| event["event"] == "spill")
        .and_then(|event| event["states"].as_u64())
}

#[test]
fn a_lower_ratio_starts_the_spill_earlier_and_changes_no_result() {
    let (high, high_events) = run("0.75");
    let (low, low_events) = run("0.4");
    for report in [&high, &low] {
        assert_eq!(report["jobs"][0]["actual"], "Holds", "{report}");
        assert_eq!(report["jobs"][0]["states"], 1_001_001, "{report}");
    }
    let (high_at, low_at) = (first_spill(&high_events), first_spill(&low_events));
    assert!(low_at.is_some(), "no spill at 0.4");
    assert!(
        high_at.is_none_or(|high| low_at.unwrap() < high),
        "spill at {low_at:?} (0.4) against {high_at:?} (0.75)"
    );
}

#[test]
fn a_ratio_outside_the_range_is_an_error() {
    for ratio in ["0.05", "0.99", "high", "1.5"] {
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args(["check", WIDE, "--eviction-threshold", ratio])
            .output()
            .unwrap();
        assert!(!output.status.success(), "{ratio}");
        let text = String::from_utf8_lossy(&output.stderr);
        assert!(
            text.contains("needs a ratio from 0.10 to 0.95"),
            "{ratio}: {text}"
        );
    }
}
