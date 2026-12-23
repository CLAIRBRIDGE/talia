#![cfg(target_os = "linux")]

use super::{TempRoot, engine_lock};
use serde_json::Value;
use std::fs::File;
use std::process::Command;

const WIDE: &str = "tests/fixtures/observe/stop_wide.tal";

fn hard_limit_kb(limit_mb: u64) -> u64 {
    (limit_mb + (limit_mb / 4).max(64)) * 1024
}

#[expect(
    clippy::zombie_processes,
    reason = "wait4 reaps the child and returns its peak RSS"
)]
fn run_with_peak(model: &str, args: &[&str]) -> (Option<i32>, Value, u64) {
    let root = TempRoot::new();
    let (out, err) = (root.0.join("stdout"), root.0.join("stderr"));
    let child = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            model,
            "--engine",
            "native",
            "--json",
            "--timeout",
            "120",
            "--exact",
        ])
        .args(args)
        .env("XDG_CACHE_HOME", &root.0)
        .stdout(File::create(&out).unwrap())
        .stderr(File::create(&err).unwrap())
        .spawn()
        .unwrap();
    let pid = child.id() as libc::pid_t;
    let mut status = 0;
    let mut usage = std::mem::MaybeUninit::<libc::rusage>::zeroed();
    // SAFETY: wait4 on our own child writes the status and its resource usage.
    let waited = unsafe { libc::wait4(pid, &mut status, 0, usage.as_mut_ptr()) };
    assert_eq!(waited, pid);
    // SAFETY: wait4 returned the child, so it wrote `usage`.
    let peak_kb = unsafe { usage.assume_init() }.ru_maxrss as u64;
    let code = libc::WIFEXITED(status).then(|| libc::WEXITSTATUS(status));
    let stdout = std::fs::read(&out).unwrap();
    let stderr = String::from_utf8_lossy(&std::fs::read(&err).unwrap()).into_owned();
    let report = serde_json::from_slice(&stdout)
        .unwrap_or_else(|error| panic!("{error}: {}{stderr}", String::from_utf8_lossy(&stdout)));
    (code, report, peak_kb)
}

fn assert_stopped(report: &Value, limit_mb: u64) {
    for job in report["jobs"].as_array().unwrap() {
        assert_eq!(job["actual"], "ToolError", "{job}");
        assert_eq!(job["reason"], "memory limit", "{job}");
        let error = job["error"].as_str().unwrap();
        assert!(
            error.contains(&format!("is over the limit of {limit_mb} MB")),
            "{error}"
        );
    }
}

#[test]
fn one_wide_level_at_the_default_worker_count_stops_under_the_hard_limit() {
    if !talia::test_tools::own_process::proceed(
        module_path!(),
        "one_wide_level_at_the_default_worker_count_stops_under_the_hard_limit",
    ) {
        return;
    }
    let _guard = engine_lock();
    let (code, report, peak_kb) = run_with_peak(WIDE, &["--memory-limit", "128"]);
    assert_eq!(code, Some(1), "{report}");
    assert_stopped(&report, 128);
    assert!(
        peak_kb <= hard_limit_kb(128),
        "peak {peak_kb} kB over the hard limit of {} kB",
        hard_limit_kb(128)
    );
}

#[test]
fn a_graph_folder_run_stops_under_the_hard_limit_with_a_report() {
    if !talia::test_tools::own_process::proceed(
        module_path!(),
        "a_graph_folder_run_stops_under_the_hard_limit_with_a_report",
    ) {
        return;
    }
    let _guard = engine_lock();
    let root = TempRoot::new();
    let dir = root.0.join("graph");
    let dir = dir.to_str().unwrap();
    let limit_mb = 128;
    let (code, report, peak_kb) = run_with_peak(
        WIDE,
        &[
            "--workers",
            "1",
            "--memory-limit",
            &limit_mb.to_string(),
            "--graph-dir",
            dir,
        ],
    );
    assert_eq!(code, Some(1), "{report}");
    assert_stopped(&report, limit_mb);
    assert!(
        peak_kb <= hard_limit_kb(limit_mb),
        "peak {peak_kb} kB over the hard limit of {} kB",
        hard_limit_kb(limit_mb)
    );
    assert!(
        !std::path::Path::new(dir).exists(),
        "a graph folder of a stopped run"
    );
}
