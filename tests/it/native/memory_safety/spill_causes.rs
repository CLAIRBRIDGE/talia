#![cfg(unix)]

use super::{TempRoot, engine_lock};
use serde_json::Value;
use std::{
    fs,
    path::Path,
    process::{Child, Command, Output, Stdio},
    thread,
    time::{Duration, Instant},
};

const SETTING: &str = "TALIA_TEST_SPILL_AT_STATES";
const NEVER: &str = "1000000000000";
const PULSE: &str = "TALIA_TEST_RESIDENT_AT_EXPANDED";
const PAUSE: &str = "TALIA_TEST_SPILL_WRITE_PAUSE";
const PULSE_AFTER: &str = "3";
const GRID: &str = "tests/fixtures/observe/spill_grid.tal";
const GRID_LEVEL: u64 = 2001;
const CHAIN: &str = "tests/fixtures/observe/spill_chain.tal";

fn check(model: &str, root: &TempRoot, log: &Path, limit_mb: &str) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args(["check", model, "--engine", "native", "--workers", "1"])
        .args(["--memory-limit", limit_mb, "--timeout", "120", "--json"])
        .arg("--exact")
        .arg("--engine-log")
        .arg(log)
        .env("XDG_CACHE_HOME", &root.0)
        .env_remove(SETTING)
        .env_remove(PULSE)
        .env_remove(PAUSE)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    command
}

fn text(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn interrupt(child: &Child) {
    // SAFETY: the child PID is live and belongs to this test.
    assert_eq!(
        unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGINT) },
        0
    );
}

fn interrupt_at_spill(mut child: Child, cache: &Path, period: Duration) -> (bool, Output) {
    let deadline = Instant::now() + Duration::from_secs(120);
    loop {
        let spilled = fs::read_dir(cache).is_ok_and(|entries| {
            entries.filter_map(Result::ok).any(|entry| {
                entry
                    .file_name()
                    .to_string_lossy()
                    .starts_with("native-spill-")
            })
        });
        if spilled {
            interrupt(&child);
            return (true, child.wait_with_output().unwrap());
        }
        if child.try_wait().unwrap().is_some() {
            return (false, child.wait_with_output().unwrap());
        }
        if Instant::now() >= deadline {
            child.kill().unwrap();
            panic!("the run did not spill in 120 s");
        }
        thread::sleep(period);
    }
}

fn no_spill_folder(cache: &Path) -> bool {
    fs::read_dir(cache).is_ok_and(|mut entries| entries.next().is_none())
}

fn events(log: &Path, name: &str) -> Vec<Value> {
    let marker = format!("\"event\":\"{name}\"");
    fs::read_to_string(log)
        .unwrap()
        .lines()
        .filter(|line| line.contains(&marker))
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

#[test]
fn resident_memory_starts_the_native_spill() {
    let _guard = engine_lock();
    let root = TempRoot::new();
    let cache = root.0.join("talia");
    let log = root.0.join("resident.jsonl");
    let child = check(GRID, &root, &log, "128")
        .args(["--disable-opt", "arena-cap"])
        .env(PULSE, PULSE_AFTER)
        .spawn()
        .unwrap();
    let (_, output) = interrupt_at_spill(child, &cache, Duration::from_millis(25));
    assert!(
        matches!(output.status.code(), Some(130 | 1)),
        "{}",
        text(&output)
    );
    let spills = events(&log, "spill");
    assert_eq!(spills.len(), 1, "{spills:?}\n{}", text(&output));
    assert!(no_spill_folder(&cache), "{}", cache.display());
    let at = spills[0]["states"].as_u64().unwrap();

    let control = root.0.join("control.jsonl");
    let stop = (at + 3 * GRID_LEVEL).to_string();
    let output = check(GRID, &root, &control, "128")
        .args(["--disable-opt", "arena-cap"])
        .args(["--max-states", &stop])
        .env(PULSE, PULSE_AFTER)
        .env(SETTING, NEVER)
        .output()
        .unwrap();
    let spills = events(&control, "spill");
    assert!(
        spills.is_empty(),
        "the estimate starts a spill by {at} states: {spills:?}"
    );
    let levels = events(&control, "level");
    let reached = levels.last().map(|level| level["states"].as_u64().unwrap());
    assert!(
        reached > Some(at),
        "the control run reached {reached:?} states, run A spilled at {at}\n{}",
        text(&output)
    );
}

#[test]
fn ctrl_c_inside_the_spill_write_abandons_the_write() {
    let _guard = engine_lock();
    for states in ["40000", "160000", "320000"] {
        let root = TempRoot::new();
        let cache = root.0.join("talia");
        let log = root.0.join("engine-log.jsonl");
        let paused = root.0.join("spill-write-paused");
        let mut child = check(CHAIN, &root, &log, "4096")
            .env(SETTING, states)
            .env(PAUSE, &paused)
            .spawn()
            .unwrap();
        let deadline = Instant::now() + Duration::from_secs(120);
        while !paused.exists() {
            if child.try_wait().unwrap().is_some() || Instant::now() >= deadline {
                child.kill().ok();
                let output = child.wait_with_output().unwrap();
                panic!(
                    "{states} states: the write did not pause\n{}",
                    text(&output)
                );
            }
            thread::sleep(Duration::from_millis(1));
        }
        interrupt(&child);
        let output = child.wait_with_output().unwrap();
        assert_eq!(output.status.code(), Some(130), "{}", text(&output));
        assert!(no_spill_folder(&cache), "{}", cache.display());
        let spills = events(&log, "spill");
        assert_eq!(spills.len(), 1, "{spills:?}");
        assert_eq!(spills[0]["states"].to_string(), states, "{}", spills[0]);
        assert_eq!(spills[0]["complete"], false, "{}", spills[0]);
        assert_eq!(spills[0]["bytes"].to_string(), "0", "{}", spills[0]);
        let writes = events(&log, "spill_write");
        assert_eq!(writes.len(), 1, "{states} states: {writes:?}");
        assert_eq!(writes[0]["complete"], false, "{states} states: {writes:?}");
        let bytes = writes[0]["bytes"].as_u64().unwrap();
        assert!(bytes > 0, "{states} states: {writes:?}");
        eprintln!("spill write at {states} states abandoned after {bytes} bytes");
    }
}
