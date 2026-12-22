#![cfg(unix)]

use crate::support;

use serde_json::Value;
use std::{
    fs,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

static TEMP_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let id = TEMP_ID.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "talia-stops-{label}-{}-{nanos}-{id}",
            std::process::id()
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn write_executable(path: &Path, source: &str) {
    fs::write(path, source).unwrap();
    let mut permissions = fs::metadata(path).unwrap().permissions();
    permissions.set_mode(0o755);
    fs::set_permissions(path, permissions).unwrap();
}

const WIDE: &str = "state x: Int\nstate y: Int\ninit {\n  x = 0\n  y = 0\n}\naction more_x { next { x' = x + 1 } }\naction more_y { next { y' = y + 1 } }\nstep {\n  choose {\n    more_x\n    more_y\n  }\n}\ninvariant early { x + y < 3 }\ninvariant far { x >= 0 }\nspec main {\n  expect Counterexample for early\n}\n";

const DEEP: &str = "state x: Int\ninit { x = 0 }\naction go {\n  require x < 10\n  next { x' = x + 1 }\n}\nstep { go }\ninvariant below_six { x < 6 }\nspec main {}\n";

fn model(directory: &Path, name: &str, source: &str) -> PathBuf {
    let path = directory.join(name);
    fs::write(&path, source).unwrap();
    path
}

fn text(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn jobs(output: &Output) -> Vec<(String, String, Value)> {
    let report: Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", text(output)));
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|job| job["reason"] != "not selected")
        .map(|job| {
            (
                job["property"].as_str().unwrap().to_string(),
                job["actual"].as_str().unwrap().to_string(),
                job["matched"].clone(),
            )
        })
        .collect()
}

fn assert_stopped(output: &Output, property: &str, actual: &str) {
    assert_eq!(output.status.code(), Some(1), "{}", text(output));
    let jobs = jobs(output);
    for (name, outcome, _) in &jobs {
        assert!(
            !matches!(outcome.as_str(), "Holds" | "Unreachable" | "InductiveHolds"),
            "{name} claims {outcome} after a stop: {}",
            text(output)
        );
    }
    assert!(
        jobs.iter()
            .any(|(name, outcome, _)| name == property && outcome == actual),
        "{property} is not {actual}: {}",
        text(output)
    );
}

fn native(directory: &Path, path: &Path, extra: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("XDG_CACHE_HOME", directory)
        .args(["check", "--engine", "native", "--json", "--workers", "2"])
        .args(["--memory-limit", "512"])
        .args(extra)
        .arg(path)
        .output()
        .unwrap()
}

fn matched(output: &Output, property: &str) -> Value {
    jobs(output)
        .into_iter()
        .find(|(name, _, _)| name == property)
        .unwrap_or_else(|| panic!("no job {property}: {}", text(output)))
        .2
}

#[test]
fn native_stops_never_pass() {
    let temporary = TempDir::new("native");
    let wide = model(&temporary.0, "wide.tal", WIDE);
    let timeout = native(&temporary.0, &wide, &["--timeout", "1"]);
    assert_stopped(&timeout, "far", "Timeout");
    assert_stopped(&timeout, "early", "Counterexample");
    assert_eq!(matched(&timeout, "early"), Value::Bool(true));
    let ordered = native(&temporary.0, &wide, &["--timeout", "1", "--deterministic"]);
    assert_stopped(&ordered, "far", "Timeout");
    let parity = native(&temporary.0, &wide, &["--timeout", "1", "--tlc-parity"]);
    assert_stopped(&parity, "far", "Timeout");
    let states = native(&temporary.0, &wide, &["--max-states", "2000"]);
    assert_stopped(&states, "far", "NotChecked");
    assert_stopped(&states, "early", "Counterexample");
    assert_eq!(matched(&states, "early"), Value::Bool(true));
    let alone = native(
        &temporary.0,
        &wide,
        &["--property", "early", "--max-states", "2000"],
    );
    assert_stopped(&alone, "early", "Counterexample");
    assert_eq!(matched(&alone, "early"), Value::Bool(true));
    let alone_report: Value = serde_json::from_slice(&alone.stdout).unwrap();
    assert_eq!(
        alone_report["stopped"],
        "the state budget",
        "{}",
        text(&alone)
    );
    let parity_states = native(
        &temporary.0,
        &wide,
        &["--max-states", "2000", "--tlc-parity"],
    );
    assert_stopped(&parity_states, "far", "NotChecked");
    assert_stopped(&parity_states, "early", "Counterexample");
    assert_eq!(matched(&parity_states, "early"), Value::Bool(true));
    let parity_alone = native(
        &temporary.0,
        &wide,
        &[
            "--property",
            "early",
            "--max-states",
            "2000",
            "--tlc-parity",
        ],
    );
    let kept = [(
        "early".to_string(),
        "Counterexample".to_string(),
        Value::Bool(true),
    )];
    assert_eq!(jobs(&parity_alone), kept, "{}", text(&parity_alone));
    let millis = native(&temporary.0, &wide, &["--max-millis", "500"]);
    assert_eq!(millis.status.code(), Some(1), "{}", text(&millis));
    assert!(
        jobs(&millis)
            .iter()
            .all(|(name, outcome, matched)| if name == "early" {
                outcome == "Counterexample" && matched == &Value::Bool(true)
            } else {
                matches!(outcome.as_str(), "NotChecked" | "NotRun") && matched.is_null()
            }),
        "{}",
        text(&millis)
    );
}

fn scan_cut(work: u32) -> String {
    format!(
        "const work = {work}\nstate x: Int\ninit {{ x = 0 }}\naction go {{\n  require x < 2000\n  next {{ x' = x + 1 }}\n}}\nstep {{ go }}\nfn heavy(v: Int) -> Bool {{\n  all i in 0..work {{ all j in 0..250 {{ i + j + v >= 0 }} }}\n}}\ntemporal small {{ always {{ heavy(x) && x < 1999 }} && eventually {{ x == 2000 }} }}\nspec main {{\n  expect Deadlock for small\n}}\n"
    )
}

#[test]
fn scan_cut_by_the_deadline_is_timeout() {
    let temporary = TempDir::new("scan");
    let heavy = model(&temporary.0, "heavy.tal", &scan_cut(300));
    let light = model(&temporary.0, "light.tal", &scan_cut(1));
    for parity in [&[][..], &["--tlc-parity"][..]] {
        let long = [parity, &["--timeout", "300"][..]].concat();
        let complete = native(&temporary.0, &light, &long);
        assert_stopped(&complete, "small", "Counterexample");
        let short = [parity, &["--timeout", "1"][..]].concat();
        let cut = native(&temporary.0, &heavy, &short);
        assert_stopped(&cut, "small", "Timeout");
        assert!(
            text(&cut).contains("native liveness checking timed out"),
            "{}",
            text(&cut)
        );
    }
}

fn eligible_scan_cut(fails_at: u32) -> String {
    scan_cut(300).replace(
        "always { heavy(x) && x < 1999 } && eventually { x == 2000 }",
        &format!("always {{ heavy(x) && x < {fails_at} }}"),
    )
}

#[test]
fn eligible_heavy_body_times_out_during_search() {
    let temporary = TempDir::new("eligible-search");
    let path = model(&temporary.0, "heavy.tal", &eligible_scan_cut(1999));
    for parity in [&[][..], &["--tlc-parity"][..]] {
        let args = [parity, &["--timeout", "1"][..]].concat();
        let cut = native(&temporary.0, &path, &args);
        assert_stopped(&cut, "small", "Timeout");
        assert!(
            text(&cut).contains("native exploration timed out"),
            "{}",
            text(&cut)
        );
        assert!(
            jobs(&cut).iter().all(|(_, actual, _)| actual != "Deadlock"),
            "{}",
            text(&cut)
        );
    }
}

#[test]
fn eligible_heavy_body_keeps_reached_violation() {
    let temporary = TempDir::new("eligible-found");
    let path = model(&temporary.0, "heavy.tal", &eligible_scan_cut(1));
    for parity in [&[][..], &["--tlc-parity"][..]] {
        let args = [parity, &["--max-states", "4"][..]].concat();
        let cut = native(&temporary.0, &path, &args);
        assert_stopped(&cut, "small", "Counterexample");
        let report: Value = serde_json::from_slice(&cut.stdout).unwrap();
        let small = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == "small")
            .unwrap();
        assert!(
            small["error"].as_str().unwrap().contains(
                "the search stopped at the state budget; this result is what it found before the stop"
            ),
            "{}", text(&cut)
        );
        assert_eq!(small["replay"]["checked"], true, "{}", text(&cut));
        let steps = small["trace"]["steps"].as_array().unwrap();
        assert_eq!(steps.len(), 2, "{}", text(&cut));
        assert_eq!(steps[1]["changes"][0]["path"], "x", "{}", text(&cut));
        assert_eq!(steps[1]["changes"][0]["after"], 1, "{}", text(&cut));
        assert!(small["trace"]["end"].is_null(), "{}", text(&cut));
        assert!(
            jobs(&cut).iter().all(|(_, actual, _)| actual != "Deadlock"),
            "{}",
            text(&cut)
        );
    }
}

#[test]
fn simulation_stops_at_sigterm() {
    let temporary = TempDir::new("simulate");
    let path = model(
        &temporary.0,
        "sim.tal",
        "state x: Int\ninit { x = 0 }\naction up { next { x' = x + 1 } }\naction reset { next { x' = 0 } }\nstep {\n  choose {\n    up\n    reset\n  }\n}\ninvariant small { x < 3 }\nspec main {\n  expect Counterexample for small\n}\n",
    );
    let started = Instant::now();
    let child = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "--engine",
            "native",
            "--json",
            "--property",
            "small",
        ])
        .args(["--simulate", "1000000000", "--depth", "50", "--seed", "1"])
        .args(["--timeout", "120"])
        .arg(&path)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    thread::sleep(Duration::from_millis(1000));
    // SAFETY: this sends SIGTERM to the spawned talia process only.
    assert_eq!(
        unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGTERM) },
        0
    );
    let output = child.wait_with_output().unwrap();
    assert!(
        started.elapsed() < Duration::from_secs(60),
        "{}",
        text(&output)
    );
    assert_eq!(output.status.code(), Some(130), "{}", text(&output));
    let jobs = jobs(&output);
    assert!(
        jobs.iter()
            .all(|(_, outcome, matched)| outcome == "ToolError" && matched == &Value::Bool(false)),
        "{}",
        text(&output)
    );
}

fn fake_apalache(directory: &Path) -> PathBuf {
    let path = directory.join("fake-apalache");
    write_executable(
        &path,
        r#"#!/bin/sh
case "$FAKE_APALACHE" in
  oom) echo 'java.lang.OutOfMemoryError: Java heap space'; exit 1 ;;
  exit99) echo 'The outcome is: NoError'; exit 99 ;;
  step_wait)
    case "$*" in
      *--length=0*)
        config=$(echo "$*" | sed 's/.*--config=\([^ ]*\).*/\1/')
        awk '/^INIT /{print "  > Set the initialization predicate to " $2 " "} /^NEXT /{print "  > Set the transition predicate to " $2 " "}' "$config"
        exit 0 ;;
      *) exec sleep 30 ;;
    esac ;;
esac
exit 3
"#,
    );
    path
}

fn apalache(directory: &Path, mode: &str, extra: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TMPDIR", directory)
        .env("TALIA_APALACHE", fake_apalache(directory))
        .env("FAKE_APALACHE", mode)
        .args(["check", "--engine", "apalache", "--json"])
        .args(extra)
        .arg(model(directory, "deep.tal", DEEP))
        .output()
        .unwrap()
}

#[test]
fn apalache_stops_never_pass() {
    let temporary = TempDir::new("apalache");
    let memory = apalache(&temporary.0, "oom", &["--timeout", "30"]);
    assert_stopped(&memory, "below_six", "Timeout");
    assert!(text(&memory).contains("exceeded its memory limit"));
    let unknown = apalache(&temporary.0, "exit99", &["--timeout", "30"]);
    assert_stopped(&unknown, "below_six", "ToolError");
    let step = apalache(
        &temporary.0,
        "step_wait",
        &["--inductive", "below_six", "--timeout", "2"],
    );
    assert_stopped(&step, "below_six", "Timeout");
}

fn fake_z3(directory: &Path) -> PathBuf {
    let path = directory.join("fake-z3");
    write_executable(
        &path,
        r#"#!/bin/sh
while IFS= read -r line; do
  case "$line" in
    "(check-sat)")
      case "$FAKE_Z3" in
        crash) echo 'simulated Z3 crash' >&2; exit 3 ;;
        memory) exit 101 ;;
        slow) n=$((n + 1)); sleep 0.4; if [ "$n" = 1 ]; then echo sat; else echo unsat; fi ;;
        *) echo unknown ;;
      esac ;;
    "(get-info :reason-unknown)")
      case "$FAKE_Z3" in
        timeout) echo '(:reason-unknown "timeout")' ;;
        *) echo '(:reason-unknown "incomplete quantifiers")' ;;
      esac ;;
    "(exit)") exit 0 ;;
  esac
done
"#,
    );
    path
}

#[test]
fn the_symbolic_timeout_limits_the_whole_job() {
    let temporary = TempDir::new("z3-job");
    let z3 = fake_z3(&temporary.0);
    let deep = model(&temporary.0, "deep.tal", DEEP);
    let started = std::time::Instant::now();
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TALIA_Z3", &z3)
        .env("FAKE_Z3", "slow")
        .args(["check", "--engine", "symbolic", "--json", "--timeout", "1"])
        .args(["--length", "8"])
        .arg(&deep)
        .output()
        .unwrap();
    let elapsed = started.elapsed();
    assert_stopped(&output, "below_six", "Timeout");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let job = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "below_six")
        .unwrap();
    assert_eq!(job["error"], "Z3 timeout after 1 seconds", "{job}");
    assert!(
        elapsed < std::time::Duration::from_secs(4),
        "{elapsed:?}: {job}"
    );
}

#[test]
fn z3_stops_never_pass() {
    let temporary = TempDir::new("z3");
    let z3 = fake_z3(&temporary.0);
    let deep = model(&temporary.0, "deep.tal", DEEP);
    for (mode, actual) in [
        ("other", "ToolError"),
        ("timeout", "Timeout"),
        ("crash", "ToolError"),
        ("memory", "Timeout"),
    ] {
        for extra in [&["--length", "8"][..], &["--inductive", "below_six"][..]] {
            let output = Command::new(env!("CARGO_BIN_EXE_talia"))
                .env("TALIA_Z3", &z3)
                .env("FAKE_Z3", mode)
                .args(["check", "--engine", "symbolic", "--json", "--timeout", "30"])
                .args(extra)
                .arg(&deep)
                .output()
                .unwrap();
            assert_stopped(&output, "below_six", actual);
        }
    }
}

mod leftovers;
mod tool_apalache;
mod tool_tlc;
mod tool_z3;
