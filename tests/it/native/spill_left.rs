use serde_json::Value;
use std::fs;
use std::os::unix::io::AsRawFd;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

const LONG: &str = "tests/fixtures/spill_left/long.tal";
const SHORT: &str = "tests/fixtures/spill_left/short.tal";
const FORCED: [(&str, &str); 3] = [
    ("TALIA_TEST_SPILL_AT_STATES", "300"),
    ("TALIA_TEST_SEEN_AT_STATES", "100"),
    ("TALIA_TEST_SEEN_EARLY", "100"),
];

struct TempDir(PathBuf);

impl TempDir {
    fn new(name: &str) -> Self {
        let path =
            std::env::temp_dir().join(format!("talia-spill-left-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(path.join("cache/talia")).unwrap();
        Self(path)
    }

    fn root(&self) -> PathBuf {
        self.0.join("cache/talia")
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn spills(root: &Path) -> Vec<String> {
    let mut names = fs::read_dir(root)
        .map(|entries| {
            entries
                .flatten()
                .map(|entry| entry.file_name().to_string_lossy().into_owned())
                .filter(|name| name.trim_start_matches('.').starts_with("native-spill-"))
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    names.sort();
    names
}

fn start(temp: &TempDir, env: &[(&str, &str)], args: &[&str]) -> Child {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("HOME", &temp.0)
        .env("XDG_CACHE_HOME", temp.0.join("cache"))
        .envs(FORCED)
        .envs(env.iter().copied())
        .args(["check", "--workers", "2", "--json"])
        .args(args)
        .stdout(fs::File::create(temp.0.join("report.json")).unwrap())
        .stderr(Stdio::null())
        .spawn()
        .unwrap()
}

fn job(temp: &TempDir, property: &str) -> Value {
    let text = fs::read_to_string(temp.0.join("report.json")).unwrap();
    let report: Value =
        serde_json::from_str(&text).unwrap_or_else(|error| panic!("{error}: {text}"));
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .unwrap_or_else(|| panic!("no job {property}: {report}"))
        .clone()
}

fn run_watching(temp: &TempDir, mut child: Child, signal: Option<i32>) -> (Option<i32>, bool) {
    let started = Instant::now();
    let mut seen = false;
    let mut sent = false;
    loop {
        if !spills(&temp.root()).is_empty() {
            seen = true;
        }
        if let Some(status) = child.try_wait().unwrap() {
            use std::os::unix::process::ExitStatusExt;
            return (status.code().or(status.signal().map(|s| 128 + s)), seen);
        }
        if let Some(signal) = signal
            && seen
            && !sent
        {
            thread::sleep(Duration::from_millis(300));
            unsafe { libc::kill(child.id() as libc::pid_t, signal) };
            sent = true;
        }
        assert!(started.elapsed() < Duration::from_secs(120), "no end");
        thread::sleep(Duration::from_millis(10));
    }
}

#[test]
fn every_ending_but_sigkill_removes_the_spill_folder() {
    type Expect<'a> = (i32, &'a str, &'a str, Option<&'a str>);
    type Case<'a> = (
        &'a str,
        &'a [(&'a str, &'a str)],
        &'a [&'a str],
        Option<i32>,
        Expect<'a>,
    );
    let cases: [Case; 8] = [
        (
            "normal",
            &[],
            &[SHORT, "--property", "ok"],
            None,
            (0, "ok", "Holds", None),
        ),
        (
            "counterexample",
            &[],
            &[SHORT, "--property", "bad"],
            None,
            (1, "bad", "Counterexample", None),
        ),
        (
            "max-millis",
            &[],
            &[LONG, "--property", "ok", "--max-millis", "3000"],
            None,
            (1, "ok", "NotChecked", Some("budget exhausted")),
        ),
        (
            "timeout",
            &[],
            &[LONG, "--property", "ok", "--timeout", "3"],
            None,
            (1, "ok", "Timeout", None),
        ),
        (
            "memory",
            &[("TALIA_TEST_SEEN_STOP", "S200:memory")],
            &[LONG, "--property", "ok"],
            None,
            (1, "ok", "ToolError", Some("memory limit")),
        ),
        (
            "sigint",
            &[],
            &[LONG, "--property", "ok"],
            Some(libc::SIGINT),
            (130, "ok", "ToolError", Some("interrupted")),
        ),
        (
            "sigterm",
            &[],
            &[LONG, "--property", "ok"],
            Some(libc::SIGTERM),
            (130, "ok", "ToolError", Some("interrupted")),
        ),
        (
            "panic",
            &[("TALIA_TEST_PANIC_AT_SOURCE", "30000")],
            &[LONG, "--property", "ok"],
            None,
            (70, "ok", "ToolError", Some("internal error")),
        ),
    ];
    for (name, env, args, signal, (exit, property, actual, reason)) in cases {
        let temp = TempDir::new(name);
        let (code, seen) = run_watching(&temp, start(&temp, env, args), signal);
        assert!(seen, "{name}: no spill folder was made (exit {code:?})");
        assert_eq!(code, Some(exit), "{name}");
        let job = job(&temp, property);
        assert_eq!(job["actual"], actual, "{name}: {job}");
        if let Some(reason) = reason {
            assert_eq!(job["reason"], reason, "{name}: {job}");
        }
        assert_eq!(
            spills(&temp.root()),
            Vec::<String>::new(),
            "{name}: exit {code:?}"
        );
    }
}

#[test]
fn the_next_run_removes_the_folder_of_a_killed_run() {
    let temp = TempDir::new("killed");
    let (code, seen) = run_watching(
        &temp,
        start(&temp, &[], &[LONG, "--property", "ok"]),
        Some(libc::SIGKILL),
    );
    assert!(seen);
    assert_eq!(code, Some(128 + libc::SIGKILL));
    let left = spills(&temp.root());
    assert_eq!(left.len(), 1, "{left:?}");
    let log = temp.0.join("engine.jsonl");
    let log_arg = log.to_string_lossy().to_string();
    let next = start(
        &temp,
        &[],
        &[SHORT, "--property", "ok", "--engine-log", &log_arg],
    );
    run_watching(&temp, next, None);
    assert_eq!(spills(&temp.root()), Vec::<String>::new());
    let swept = fs::read_to_string(&log)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap())
        .find(|event| event["event"] == "spill_swept")
        .expect("a spill_swept event");
    assert_eq!(swept["folders"], serde_json::json!(left), "{swept}");
    assert!(swept["bytes"].as_u64().unwrap() > 0, "{swept}");
}

#[test]
fn a_live_folder_stays_and_a_dead_one_goes() {
    let temp = TempDir::new("live");
    let root = temp.root();
    let me = std::process::id();
    let locked = root.join(format!("native-spill-{me}-1-0"));
    fs::create_dir(&locked).unwrap();
    let lock = fs::File::create(locked.join("lock")).unwrap();
    assert_eq!(
        unsafe { libc::flock(lock.as_raw_fd(), libc::LOCK_EX | libc::LOCK_NB) },
        0
    );
    let kept = [
        format!("native-spill-{me}-1-0"),
        format!("native-spill-{me}-2-0"),
        format!(".native-spill-{me}-3-0"),
    ];
    let gone = ["native-spill-999999999-4-0", ".native-spill-999999999-5-0"];
    for name in kept.iter().skip(1).map(String::as_str).chain(gone) {
        fs::create_dir(root.join(name)).unwrap();
        fs::write(root.join(name).join("keys.bin"), b"data").unwrap();
    }
    run_watching(&temp, start(&temp, &[], &[SHORT, "--property", "ok"]), None);
    let mut expected = kept.to_vec();
    expected.sort();
    assert_eq!(spills(&root), expected);
    drop(lock);
}
