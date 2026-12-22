#![cfg(unix)]

use serde_json::Value;
use std::{
    fs,
    path::PathBuf,
    process::{Command, Output, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::Duration,
};

static ID: AtomicU64 = AtomicU64::new(0);

const UNBOUNDED: &str = "state n: Int\ninit { n = 0 }\naction up { next { n' = n + 1 } }\nstep { up }\ninvariant natural { n >= 0 }\nspec main {}\n";
const FINITE: &str = "state n: 0..300\ninit { n = 0 }\naction up { next { n' = if n < 300 { n + 1 } else { n } } }\nstep { up }\ninvariant natural { n >= 0 }\nspec main {}\n";

fn model(label: &str, text: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "talia-clock-note-{}-{}-{label}",
        std::process::id(),
        ID.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir_all(&dir).unwrap();
    let path = dir.join("m.tal");
    fs::write(&path, text).unwrap();
    path
}

fn command(model: &PathBuf, extra: &[&str]) -> Command {
    let mut command = text_command(model, extra);
    command.arg("--json");
    command
}

fn text_command(model: &PathBuf, extra: &[&str]) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args(["check", "--engine", "native", "--memory-limit", "512"])
        .args(extra)
        .arg(model)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    command
}

fn report(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|why| panic!("{why}: {}", String::from_utf8_lossy(&output.stdout)))
}

fn warning_kinds(report: &Value) -> Vec<String> {
    report["warnings"]
        .as_array()
        .map(|list| {
            list.iter()
                .map(|w| w["kind"].as_str().unwrap().to_string())
                .collect()
        })
        .unwrap_or_default()
}

fn stop_notes(report: &Value) -> usize {
    report["clauses"]
        .as_array()
        .map(|list| {
            list.iter()
                .filter(|c| c.as_str().is_some_and(|c| c.contains("stopped by time")))
                .count()
        })
        .unwrap_or(0)
}

fn clock_warnings(report: &Value) -> usize {
    warning_kinds(report)
        .iter()
        .filter(|k| *k == "clock_not_repeatable")
        .count()
}

#[test]
fn the_start_warning_comes_with_both_flags_and_not_with_one() {
    let finite = model("start", FINITE);
    for mode in ["--deterministic", "--tlc-parity"] {
        let both = report(
            &command(&finite, &[mode, "--max-millis", "600000"])
                .output()
                .unwrap(),
        );
        assert_eq!(clock_warnings(&both), 1, "{mode}: {both}");
        assert_eq!(
            warning_kinds(&both)[0],
            "clock_not_repeatable",
            "first: {both}"
        );
    }
    for extra in [
        vec!["--deterministic"],
        vec!["--max-millis", "600000"],
        vec!["--deterministic", "--timeout", "60"],
    ] {
        let out = report(&command(&finite, &extra).output().unwrap());
        assert_eq!(clock_warnings(&out), 0, "{extra:?}: {out}");
    }
}

#[test]
fn a_stop_by_max_millis_has_the_note() {
    let unbounded = model("millis", UNBOUNDED);
    let out = report(
        &command(
            &unbounded,
            &["--deterministic", "--max-millis", "800", "--timeout", "60"],
        )
        .output()
        .unwrap(),
    );
    assert_eq!(stop_notes(&out), 1, "{out}");
    assert_eq!(clock_warnings(&out), 1, "{out}");
}

#[test]
fn a_stop_by_timeout_has_the_note_and_no_start_warning() {
    let unbounded = model("timeout", UNBOUNDED);
    let out = report(
        &command(&unbounded, &["--deterministic", "--timeout", "1"])
            .output()
            .unwrap(),
    );
    assert_eq!(stop_notes(&out), 1, "{out}");
    assert_eq!(clock_warnings(&out), 0, "{out}");
}

#[test]
fn a_stop_by_sigint_has_the_note() {
    let unbounded = model("sigint", UNBOUNDED);
    let child = command(&unbounded, &["--deterministic", "--timeout", "60"])
        .spawn()
        .unwrap();
    thread::sleep(Duration::from_millis(1500));
    // SAFETY: this sends SIGINT to the spawned talia process only.
    assert_eq!(
        unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGINT) },
        0
    );
    let out = report(&child.wait_with_output().unwrap());
    assert_eq!(stop_notes(&out), 1, "{out}");
}

#[test]
fn a_stop_that_is_not_the_clock_has_no_note() {
    let unbounded = model("states", UNBOUNDED);
    let out = report(
        &command(&unbounded, &["--deterministic", "--max-states", "500"])
            .output()
            .unwrap(),
    );
    assert_eq!(stop_notes(&out), 0, "{out}");
}

#[test]
fn a_finished_run_has_no_note_and_one_output_at_each_count_of_workers() {
    let finite = model("finished", FINITE);
    let mut first: Option<String> = None;
    for workers in ["1", "2", "4", "8"] {
        let out = command(
            &finite,
            &[
                "--deterministic",
                "--max-millis",
                "600000",
                "--workers",
                workers,
            ],
        )
        .output()
        .unwrap();
        let parsed = report(&out);
        assert_eq!(stop_notes(&parsed), 0, "{workers}: {parsed}");
        assert_eq!(clock_warnings(&parsed), 1, "{workers}: {parsed}");
        let text = String::from_utf8_lossy(&out.stdout).to_string();
        match &first {
            None => first = Some(text),
            Some(first) => assert_eq!(first, &text, "workers {workers}"),
        }
    }
}

const FAILING: &str = "state n: Int\ninit { n = 0 }\naction up { next { n' = n + 1 } }\nstep { up }\ninvariant small { n < 100 }\nspec main {}\n";

#[test]
fn a_stop_at_first_has_no_note() {
    let failing = model("first", FAILING);
    let out = report(
        &command(
            &failing,
            &["--deterministic", "--stop-at-first", "--timeout", "60"],
        )
        .output()
        .unwrap(),
    );
    assert_eq!(stop_notes(&out), 0, "{out}");
}

#[test]
fn the_text_report_shows_the_start_warning_and_the_stop_note() {
    let unbounded = model("text", UNBOUNDED);
    let out = text_command(
        &unbounded,
        &["--deterministic", "--max-millis", "800", "--timeout", "60"],
    )
    .output()
    .unwrap();
    let text = String::from_utf8_lossy(&out.stdout);
    let warning = "warning: a time limit (--max-millis) can stop this run, and the output of a stopped run is not repeatable";
    assert_eq!(text.matches(warning).count(), 1, "{text}");
    let line = text.lines().find(|l| l.contains(warning)).unwrap();
    assert_eq!(line, warning, "{text}");
    assert_eq!(
        text.matches("stopped by time (a time limit (--max-millis))")
            .count(),
        1,
        "{text}"
    );
}

#[test]
fn a_tlc_parity_stop_by_timeout_has_the_note() {
    let unbounded = model("parity", UNBOUNDED);
    let out = report(
        &command(&unbounded, &["--tlc-parity", "--timeout", "1"])
            .output()
            .unwrap(),
    );
    assert_eq!(stop_notes(&out), 1, "{out}");
    assert_eq!(clock_warnings(&out), 0, "{out}");
}

#[test]
fn engine_parity_with_max_millis_has_the_warning_and_the_stop_note() {
    let unbounded = model("engine-parity", UNBOUNDED);
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args([
            "check",
            "--engine",
            "parity",
            "--json",
            "--memory-limit",
            "512",
        ])
        .args(["--max-millis", "1500", "--timeout", "60"])
        .arg(&unbounded)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let out = report(&command.output().unwrap());
    assert_eq!(clock_warnings(&out), 1, "{out}");
    assert_eq!(stop_notes(&out), 1, "{out}");
}

#[test]
fn one_worker_with_max_millis_alone_does_not_warn() {
    let finite = model("workers", FINITE);
    for workers in ["1", "2"] {
        let out = report(
            &command(&finite, &["--workers", workers, "--max-millis", "600000"])
                .output()
                .unwrap(),
        );
        assert_eq!(clock_warnings(&out), 0, "{workers}: {out}");
    }
}
