#![cfg(any(not(target_os = "macos"), feature = "test-hooks"))]

use serde_json::Value;
use std::process::Command;

#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "release build only: the debug binary's own memory is over the limit"
)]
fn the_charge_of_the_hash_tables_keeps_the_room_of_the_seen_sweep() {
    let (limit, states) = if cfg!(target_os = "macos") {
        ("704", 1_400_000_u64)
    } else {
        ("250", 520_000)
    };
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command.args(["check", "examples/public/ports/cf1s-folklore/model.tal"]);
    let log =
        std::env::temp_dir().join(format!("talia-memory-charge-{}.jsonl", std::process::id()));
    if cfg!(target_os = "macos") {
        command
            .env(
                "TALIA_TEST_MEMORY_WATCH_LIMIT_MB",
                talia::memory::default_stop_mb().unwrap().to_string(),
            )
            .args(["--eviction-threshold", "0.15", "--engine-log"])
            .arg(&log);
    }
    let output = command
        .args([
            "--engine",
            "native",
            "--json",
            "--workers",
            "8",
            "--memory-limit",
            limit,
            "--max-states",
            &states.to_string(),
            "--timeout",
            "280",
        ])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&output.stdout);
    let report: Value = serde_json::from_str(&text).unwrap_or_else(|error| {
        panic!(
            "no JSON report ({error}): {text}\n{}",
            String::from_utf8_lossy(&output.stderr)
        )
    });
    let jobs = report["jobs"].as_array().unwrap();
    assert!(!jobs.is_empty(), "no jobs in {report}");
    for job in jobs {
        let error = job["error"].as_str().unwrap_or("");
        assert!(
            !error.contains("memory limit"),
            "memory stop before the state target: {error}"
        );
        assert_ne!(job["actual"], "ToolError", "{job}");
        assert_eq!(
            job["states"], states,
            "the run did not reach the state limit: {job}"
        );
        assert_eq!(job["incomplete"]["budget"], "max_states", "{job}");
    }
    if cfg!(target_os = "macos") {
        let events = std::fs::read_to_string(&log).unwrap();
        std::fs::remove_file(log).unwrap();
        let budget = limit.parse::<u64>().unwrap() * 1024 * 1024;
        let mut reserved = false;
        let mut swept = false;
        for line in events.lines() {
            let event: Value = serde_json::from_str(line).unwrap();
            match event["event"].as_str() {
                Some("seen_sweep_reserve") => {
                    assert_eq!(event["ceiling"], budget, "{event}");
                    let current = event["current"].as_u64().unwrap();
                    let extra = event["extra"].as_u64().unwrap();
                    assert!(event["rebuild_charge"].as_u64().unwrap() > 0, "{event}");
                    assert!(current.saturating_add(extra) <= budget, "{event}");
                    reserved = true;
                }
                Some("seen_sweep") => {
                    assert!(reserved, "sweep without a reservation: {event}");
                    reserved = false;
                    swept = true;
                }
                _ => {}
            }
        }
        assert!(swept, "the search skipped the sweep");
    }
}
