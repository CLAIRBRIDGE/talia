#![cfg(unix)]

use serde_json::Value;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

const ENDLESS: u64 = 1_000_000_000;
const FINITE: u64 = 60;
const SPILL_AT: (&str, &str) = ("TALIA_TEST_SPILL_AT_STATES", "60");
const CHUNK: (&str, &str) = ("TALIA_TEST_LEVEL_CHUNK", "7");
const MODES: [&[&str]; 2] = [&["--exact"], &[]];
static FOLDER_ID: AtomicU64 = AtomicU64::new(0);

fn model(b_top: u64, late_only: bool, expect: bool) -> String {
    let properties = if late_only {
        "invariant late { a + b < 50 }\n"
    } else {
        "invariant early { a + b < 3 }\ninvariant small_step { a' + b' < 3 }\nreach seen { a == 2 && b == 1 }\n"
    };
    let expect = match (expect, late_only) {
        (false, _) => "",
        (true, false) => "  expect Counterexample for early, small_step\n",
        (true, true) => "  expect Counterexample for late\n",
    };
    format!(
        "state a: Int\nstate b: Int\ninit {{\n  a = 0\n  b = 0\n}}\naction a_up {{\n  require a < 60\n  next {{ a' = a + 1 }}\n}}\naction b_up {{\n  require b < {b_top}\n  next {{ b' = b + 1 }}\n}}\nstep {{\n  choose {{\n    a_up\n    b_up\n  }}\n}}\n{properties}invariant fine {{ a >= 0 }}\ntemporal grows {{ eventually {{ b > {ENDLESS} }} }}\nspec main {{\n  allow Deadlock\n  check {}fine\n{expect}}}\nspec live {{\n  allow Deadlock\n  check grows\n}}\n",
        if late_only {
            "late, "
        } else {
            "early, small_step, seen, "
        }
    )
}

struct Folder(PathBuf);

impl Folder {
    fn new() -> Self {
        let id = FOLDER_ID.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("talia-stop-verdict-{}-{id}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn log(&self) -> String {
        std::fs::read_to_string(self.0.join("engine.jsonl")).unwrap_or_default()
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn command(folder: &Folder, text: &str, args: &[&str], settings: &[(&str, &str)]) -> Command {
    let path = folder.0.join("model.tal");
    std::fs::write(&path, text).unwrap();
    let scenario = if args.contains(&"live") {
        "live"
    } else {
        "main"
    };
    let args: Vec<&str> = args.iter().copied().filter(|arg| *arg != "live").collect();
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args([
            "check",
            "--engine",
            "native",
            "--json",
            "--scenario",
            scenario,
        ])
        .arg("--engine-log")
        .arg(folder.0.join("engine.jsonl"))
        .args(&args)
        .arg(&path)
        .env("XDG_CACHE_HOME", &folder.0)
        .env_remove("TALIA_TEST_SPILL_AT_STATES")
        .env_remove("TALIA_TEST_LEVEL_CHUNK")
        .envs(settings.iter().copied());
    command
}

struct Run {
    code: Option<i32>,
    report: Value,
    name: String,
}

impl Run {
    fn new(output: Output, name: String) -> Self {
        let report = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
            panic!(
                "{name}: {error}: {}\n{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            )
        });
        Self {
            code: output.status.code(),
            report,
            name,
        }
    }

    fn job(&self, property: &str) -> &Value {
        self.report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == property)
            .unwrap_or_else(|| panic!("{}: no job {property}: {}", self.name, self.report))
    }
}

fn run(text: &str, args: &[&str], settings: &[(&str, &str)]) -> Run {
    let folder = Folder::new();
    let output = command(&folder, text, args, settings).output().unwrap();
    Run::new(output, format!("{args:?} {settings:?}"))
}

fn interrupted(text: &str, args: &[&str], settings: &[(&str, &str)]) -> Run {
    let folder = Folder::new();
    let child = command(&folder, text, args, settings)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let started = Instant::now();
    while !folder.log().lines().any(|line| {
        serde_json::from_str::<Value>(line).is_ok_and(|event| {
            event["event"] == "level" && event["states"].as_u64().is_some_and(|n| n >= 2000)
        })
    }) {
        assert!(
            started.elapsed() < Duration::from_secs(60),
            "{args:?}: no level"
        );
        std::thread::sleep(Duration::from_millis(20));
    }
    // SAFETY: the child is ours and still runs: it is waited on below.
    assert_eq!(
        unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGINT) },
        0
    );
    Run::new(
        child.wait_with_output().unwrap(),
        format!("SIGINT {args:?}"),
    )
}

fn complete_traces(late_only: bool, mode: &[&str]) -> Value {
    let mut args = vec!["--workers", "1"];
    args.extend(mode);
    let complete = run(&model(FINITE, late_only, false), &args, &[]);
    let names: &[&str] = if late_only {
        &["late"]
    } else {
        &["early", "small_step", "seen"]
    };
    names
        .iter()
        .map(|name| {
            let job = complete.job(name);
            assert!(job["trace"].is_object(), "{}: {job}", complete.name);
            (name.to_string(), job["trace"].clone())
        })
        .collect::<serde_json::Map<_, _>>()
        .into()
}

fn placeless(trace: &Value) -> Value {
    match trace {
        Value::Object(map) => Value::Object(
            map.iter()
                .filter(|(key, _)| key.as_str() != "file")
                .map(|(key, value)| (key.clone(), placeless(value)))
                .collect(),
        ),
        Value::Array(items) => Value::Array(items.iter().map(placeless).collect()),
        other => other.clone(),
    }
}

fn assert_kept(run: &Run, late_only: bool, expect: bool, cause: &str, complete: Option<&Value>) {
    let found: &[(&str, &str)] = if late_only {
        &[("late", "Counterexample")]
    } else {
        &[
            ("early", "Counterexample"),
            ("small_step", "Counterexample"),
            ("seen", "Witness"),
        ]
    };
    let name = &run.name;
    for (property, actual) in found {
        let job = run.job(property);
        assert_eq!(job["actual"], *actual, "{name} {property}: {job}");
        let matched = expect || *actual == "Witness";
        assert_eq!(job["matched"], matched, "{name} {property}: {job}");
        assert_eq!(job["reason"], "search stopped", "{name} {property}: {job}");
        let error = job["error"].as_str().unwrap_or_default();
        assert!(
            error.contains(&format!("the search stopped at {cause}")),
            "{name} {property}: {job}"
        );
        assert_eq!(job["replay"]["checked"], true, "{name} {property}: {job}");
        assert!(job["incomplete"].is_null(), "{name} {property}: {job}");
        if let Some(complete) = complete {
            let (trace, expected) = (placeless(&job["trace"]), placeless(&complete[property]));
            assert_eq!(trace, expected, "{name} {property}");
        } else {
            assert!(job["trace"].is_object(), "{name} {property}: {job}");
        }
    }
    for property in ["fine", "<structural>"] {
        let job = run.job(property);
        assert!(
            matches!(
                job["actual"].as_str(),
                Some("NotChecked" | "Timeout" | "ToolError")
            ),
            "{name} {property}: {job}"
        );
        assert_ne!(job["matched"], true, "{name} {property}: {job}");
        assert!(job["trace"].is_null(), "{name} {property}: {job}");
    }
}

fn each_case(mut check: impl FnMut(bool, &str, &[&str], bool, Option<&Value>)) {
    for late_only in [false, true] {
        for mode in MODES {
            let complete = complete_traces(late_only, mode);
            for workers in ["1", "4"] {
                for expect in [false, true] {
                    let traces = (workers == "1").then_some(&complete);
                    check(late_only, workers, mode, expect, traces);
                }
            }
        }
    }
}

fn stopped_by(stop: &[&str], cause: &str, code: i32, settings: &[(&str, &str)]) {
    each_case(|late_only, workers, mode, expect, complete| {
        let mut args = vec!["--workers", workers];
        args.extend(mode);
        args.extend(stop);
        let run = run(&model(ENDLESS, late_only, expect), &args, settings);
        assert_eq!(run.code, Some(code), "{}: {}", run.name, run.report);
        assert_kept(&run, late_only, expect, cause, complete);
    });
}

#[test]
fn a_violation_found_before_max_states_is_kept() {
    stopped_by(&["--max-states", "5000"], "the state budget", 1, &[]);
}

#[test]
fn a_violation_found_before_max_millis_is_kept() {
    stopped_by(&["--max-millis", "1000"], "the time budget", 1, &[]);
}

#[test]
fn a_violation_found_before_the_timeout_is_kept_and_matched() {
    stopped_by(&["--timeout", "1"], "the timeout", 1, &[]);
}

#[test]
fn a_violation_found_before_the_memory_limit_is_kept() {
    let settings = [
        ("TALIA_TEST_SPILL_AT_STATES", "2000"),
        ("TALIA_TEST_SEEN_AT_STATES", "2000"),
        ("TALIA_TEST_SEEN_STOP", "K:memory"),
    ];
    each_case(|late_only, workers, mode, expect, complete| {
        let mut args = vec![
            "--workers",
            workers,
            "--memory-limit",
            "256",
            "--timeout",
            "60",
        ];
        args.extend(mode);
        let run = run(&model(ENDLESS, late_only, expect), &args, &settings);
        assert_eq!(run.code, Some(1), "{}: {}", run.name, run.report);
        assert_kept(&run, late_only, expect, "the memory limit", complete);
        let fine = run.job("fine");
        assert_eq!(fine["reason"], "memory limit", "{}: {fine}", run.name);
        assert!(
            fine["error"]
                .as_str()
                .unwrap()
                .contains("test stop in phase K"),
            "{}: {fine}",
            run.name
        );
    });
}

#[test]
fn a_violation_found_before_sigint_is_kept_and_the_run_exits_130() {
    each_case(|late_only, workers, mode, expect, complete| {
        let mut args = vec!["--workers", workers, "--timeout", "120"];
        args.extend(mode);
        let run = interrupted(&model(ENDLESS, late_only, expect), &args, &[]);
        assert_eq!(run.code, Some(130), "{}: {}", run.name, run.report);
        let cause = "an interrupt (Ctrl-C or SIGTERM)";
        assert_kept(&run, late_only, expect, cause, complete);
        assert_eq!(run.job("fine")["reason"], "interrupted", "{}", run.name);
    });
}

#[test]
fn a_violation_found_before_a_stop_inside_a_level_on_disk_is_kept() {
    each_case(|late_only, workers, mode, expect, complete| {
        let mut args = vec!["--workers", workers];
        args.extend(mode);
        let text = model(ENDLESS, late_only, expect);
        let budget = [args.clone(), vec!["--max-states", "5000"]].concat();
        let disk = run(&text, &budget, &[SPILL_AT, CHUNK]);
        assert_eq!(disk.code, Some(1), "{}: {}", disk.name, disk.report);
        assert_kept(&disk, late_only, expect, "the state budget", complete);
        let sigint = [args, vec!["--timeout", "120"]].concat();
        let disk = interrupted(&text, &sigint, &[SPILL_AT, CHUNK]);
        assert_eq!(disk.code, Some(130), "{}: {}", disk.name, disk.report);
        assert_kept(&disk, late_only, expect, "an interrupt", complete);
    });
}

#[test]
fn a_deadlock_found_before_max_states_is_kept_and_not_matched() {
    let text = "state a: Int\nstate stuck: Bool\ninit {\n  a = 0\n  stuck = False\n}\naction up {\n  require !stuck\n  next { a' = a + 1 }\n}\naction jam {\n  require !stuck && a == 2\n  next { stuck' = True }\n}\nstep {\n  choose {\n    up\n    jam\n  }\n}\ninvariant fine { a >= 0 }\nspec main {\n  expect Deadlock for fine\n}\n";
    for mode in MODES {
        let mut args = vec!["--workers", "1", "--max-states", "2000"];
        args.extend(mode);
        let run = run(text, &args, &[]);
        assert_eq!(run.code, Some(1), "{}: {}", run.name, run.report);
        let job = run.job("fine");
        assert_eq!(job["actual"], "Deadlock", "{job}");
        assert_eq!(job["matched"], false, "{job}");
        assert!(job["trace"].is_object(), "{job}");
        assert_eq!(job["replay"]["checked"], true, "{job}");
        let reason = job["reason"].as_str().unwrap_or_default();
        assert!(reason.starts_with("search stopped"), "{job}");
    }
}

#[test]
fn a_liveness_job_keeps_the_result_of_the_stop() {
    let text = model(ENDLESS, false, false);
    for (stop, actual) in [
        (&["--max-states", "5000"][..], "NotChecked"),
        (&["--timeout", "1"], "Timeout"),
    ] {
        let args = [&["live", "--workers", "1"][..], stop].concat();
        let run = run(&text, &args, &[]);
        let job = run.job("grows");
        assert_eq!(job["actual"], actual, "{}: {job}", run.name);
        assert_ne!(job["matched"], true, "{job}");
        assert!(job["trace"].is_null(), "{job}");
    }
}

fn failed_spawn(thread: &str, text: &str, args: &[&str]) {
    let folder = Folder::new();
    let settings = [("TALIA_TEST_FAIL_SPAWN", thread)];
    let run = Run::new(
        command(&folder, text, args, &settings).output().unwrap(),
        format!("{thread} {args:?}"),
    );
    assert_eq!(run.code, Some(1), "{}: {}", run.name, run.report);
    let jobs = run.report["jobs"].as_array().unwrap();
    let jobs: Vec<_> = jobs
        .iter()
        .filter(|job| job["reason"] != "not selected")
        .collect();
    assert!(!jobs.is_empty(), "{}", run.name);
    for job in jobs {
        assert_eq!(job["actual"], "ToolError", "{}: {job}", run.name);
        assert_eq!(job["reason"], "memory limit", "{}: {job}", run.name);
        let error = job["error"].as_str().unwrap_or_default();
        assert!(
            error.contains(&format!("the thread {thread} could not start")),
            "{}: {job}",
            run.name
        );
    }
}

#[test]
fn a_publication_worker_that_cannot_start_stops_the_run_with_a_report() {
    let text = "state x: Int\ninit { x = 0 }\naction jump {\n  require x == 0\n  choose v in 0..9999 {\n    next { x' = v }\n  }\n}\naction back {\n  require x > 0\n  next { x' = 0 }\n}\nstep {\n  choose {\n    jump\n    back\n  }\n}\ninvariant small { x < 9000 }\ntemporal reaches { eventually { x == 5 } }\nspec main {\n  fair jump\n  fair back\n}\n";
    failed_spawn(
        "talia-native-publication",
        text,
        &["--workers", "4", "--disable-opt", "seen-disk"],
    );
}

#[test]
fn a_search_thread_that_cannot_start_stops_the_run_with_a_report() {
    let text = model(ENDLESS, false, false);
    let args = ["--workers", "4", "--max-states", "3000"];
    failed_spawn("talia-native-worker", &text, &args);
    failed_spawn("talia-native-evaluation", &text, &args);
}
