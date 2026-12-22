use std::process::{Command, Output};

const MODEL: &str = "tests/fixtures/contracts/bool_reflexive.tal";
const MIB: u64 = 1024 * 1024;

fn check(extra: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", MODEL, "--engine", "native", "--json"])
        .args(extra)
        .output()
        .unwrap()
}

fn gib(bytes: u64) -> String {
    format!("{:.1} GiB", bytes as f64 / (1024 * MIB) as f64)
}

#[test]
fn a_native_run_with_no_memory_limit_prints_and_reports_its_two_limits() {
    let output = check(&[]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(0), "{stderr}");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let note = &report["memory_default"];
    let spill = note["disk_use_starts_bytes"]
        .as_u64()
        .expect("a start of disk use");
    let stop = note["stop_bytes"].as_u64().expect("a stop");
    assert!(
        (spill * 90).abs_diff(stop * 75) < 200 * MIB,
        "{spill} {stop}"
    );
    assert!(spill < stop, "{spill} {stop}");
    let line = format!(
        "memory: no --memory-limit given; disk use of the native search starts at {} (75% of RAM), stop at {}",
        gib(spill),
        gib(stop)
    );
    assert_eq!(stderr.lines().next(), Some(line.as_str()), "{stderr}");
    assert_eq!(
        stderr.matches("memory: no --memory-limit").count(),
        1,
        "{stderr}"
    );
}

#[test]
fn a_native_run_with_a_memory_limit_prints_no_default_and_has_no_field() {
    let output = check(&["--memory-limit", "2048"]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(0), "{stderr}");
    assert!(!stderr.contains("no --memory-limit given"), "{stderr}");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert!(report.get("memory_default").is_none(), "{report:#}");
}

#[test]
fn an_apalache_run_with_no_memory_limit_says_its_share_in_line_and_report() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TALIA_APALACHE", "/definitely/missing/apalache")
        .args([
            "check",
            MODEL,
            "--engine",
            "apalache",
            "--property",
            "reflexive",
            "--json",
        ])
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{stderr}");
    assert!(
        stderr
            .lines()
            .next()
            .is_some_and(|line| line.starts_with("memory: no --memory-limit given; Apalache gets ")),
        "{stderr}"
    );
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let note = &report["memory_default"];
    assert!(note["apalache_bytes"].as_u64().unwrap() > 0, "{report:#}");
    assert!(note.get("disk_use_starts_bytes").is_none(), "{report:#}");
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn trim_watch_threshold(extra: &[&str], name: &str) -> (u64, serde_json::Value) {
    let log = std::env::temp_dir().join(format!(
        "talia-trim-watch-{}-{name}.jsonl",
        std::process::id()
    ));
    let log_arg = log.to_str().unwrap().to_string();
    let mut args = vec!["--engine-log", log_arg.as_str()];
    args.extend_from_slice(extra);
    let output = check(&args);
    assert_eq!(
        output.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let text = std::fs::read_to_string(&log).unwrap();
    let _ = std::fs::remove_file(&log);
    let summary = text
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .find(|event| event["event"] == "trim_summary")
        .expect("a trim_summary event");
    (summary["watch_threshold"].as_u64().unwrap(), report)
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn a_run_with_no_memory_limit_starts_the_trim_watch_with_the_default_threshold() {
    let (threshold, report) = trim_watch_threshold(&[], "default");
    let spill = report["memory_default"]["disk_use_starts_bytes"]
        .as_u64()
        .unwrap();
    let expected = (spill / 10).min(256 * MIB) / 2;
    assert!(
        threshold.abs_diff(expected) <= MIB,
        "{threshold} {expected}"
    );
    assert!(threshold > 0);
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn the_trim_watch_threshold_follows_the_limit_and_the_switch_turns_it_off() {
    let (threshold, _) = trim_watch_threshold(&["--memory-limit", "600"], "limit");
    assert_eq!(threshold, 30 * MIB);
    let (off, _) = trim_watch_threshold(
        &["--memory-limit", "600", "--disable-opt", "trim-watch"],
        "off",
    );
    assert_eq!(off, 0);
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn coffee_can_events(extra: &[&str], name: &str) -> (Output, Vec<serde_json::Value>) {
    let log = std::env::temp_dir().join(format!(
        "talia-watch-stop-{}-{name}.jsonl",
        std::process::id()
    ));
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "examples/public/ports/CoffeeCan/model.tal",
            "--scenario",
            "coffee_can_1000_beans",
            "--engine",
            "native",
            "--json",
            "--workers",
            "4",
            "--memory-limit",
            "250",
            "--engine-log",
            log.to_str().unwrap(),
        ])
        .args(extra)
        .output()
        .unwrap();
    let text = std::fs::read_to_string(&log).unwrap();
    let _ = std::fs::remove_file(&log);
    let events = text
        .lines()
        .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
        .collect();
    (output, events)
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[test]
fn the_memory_watch_reads_nothing_after_a_stop_or_the_end_of_the_search() {
    let (output, events) = coffee_can_events(&[], "stop");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["jobs"][0]["reason"], "memory limit", "{report:#}");
    let search = events
        .iter()
        .find(|e| e["event"] == "search")
        .expect("a search event");
    assert_eq!(search["interrupted"], true);
    let at = search["t_ms"].as_f64().unwrap();
    let late: Vec<_> = events
        .iter()
        .filter(|e| e["event"] == "trim" && e["t_ms"].as_f64().unwrap() > at)
        .collect();
    assert!(
        late.is_empty(),
        "a watch trim after the search ended: {late:?}"
    );
    let summary = events
        .iter()
        .find(|e| e["event"] == "trim_summary")
        .unwrap();
    assert!(
        summary["reads"]["free_reads"].as_u64().is_some(),
        "{summary}"
    );
}
