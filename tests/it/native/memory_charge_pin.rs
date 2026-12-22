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
    for job in report["jobs"].as_array().unwrap() {
        let error = job["error"].as_str().unwrap_or("");
        assert!(
            !error.contains("memory limit"),
            "the run stopped at its memory limit (the charge no longer keeps the room of the sweep): {error}"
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
        assert!(
            events
                .lines()
                .any(|line| serde_json::from_str::<Value>(line).unwrap()["event"] == "seen_sweep"),
            "the larger macOS budget skipped the sweep"
        );
    }
}
