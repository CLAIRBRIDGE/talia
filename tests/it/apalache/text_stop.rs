use serde_json::Value;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const MODEL: &str =
    "tests/generated/corpus/fuzz_diff/015-apalache-text-writing-ignores-timeout/main.tal";

fn talia(timeout: &str) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args([
            "check", MODEL, "--engine", "apalache", "--json", "--length", "5",
        ])
        .args(["--timeout", timeout])
        .env(
            "TALIA_APALACHE",
            "tests/fixtures/contracts/no-apalache-binary",
        )
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    command
}

fn jobs(stdout: &[u8]) -> Vec<Value> {
    let report: Value = serde_json::from_slice(stdout).expect("a talia-check-v1 report");
    report["jobs"].as_array().expect("jobs").clone()
}

#[test]
fn the_apalache_text_write_ends_at_its_time_limit_with_a_report() {
    let mut child = talia("2").spawn().unwrap();
    let start = Instant::now();
    while child.try_wait().unwrap().is_none() {
        if start.elapsed() > Duration::from_secs(30) {
            child.kill().unwrap();
            panic!("talia did not end at --timeout 2 within 30 s");
        }
        std::thread::sleep(Duration::from_millis(50));
    }
    let output = child.wait_with_output().unwrap();
    let jobs = jobs(&output.stdout);
    assert!(!jobs.is_empty());
    for job in jobs {
        assert_eq!(job["actual"], "Timeout", "{job:#}");
        let error = job["error"].as_str().unwrap_or_default();
        assert!(
            error.starts_with("Talia stopped writing the Apalache text at --timeout (2 s)")
                && error.contains("known-limits.md"),
            "{error}"
        );
    }
}

#[test]
fn sigterm_ends_the_apalache_text_write() {
    let mut child = talia("600").spawn().unwrap();
    std::thread::sleep(Duration::from_secs(3));
    let sent = Instant::now();
    // SAFETY: the pid is the live child that this test started.
    assert_eq!(
        unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGTERM) },
        0
    );
    let output = loop {
        if child.try_wait().unwrap().is_some() {
            break child.wait_with_output().unwrap();
        }
        assert!(
            sent.elapsed() < Duration::from_secs(20),
            "talia did not end on SIGTERM"
        );
        std::thread::sleep(Duration::from_millis(50));
    };
    let jobs = jobs(&output.stdout);
    assert!(!jobs.is_empty());
    for job in jobs {
        assert_eq!(job["actual"], "NotChecked", "{job:#}");
        assert_eq!(job["reason"], "interrupted", "{job:#}");
    }
}
