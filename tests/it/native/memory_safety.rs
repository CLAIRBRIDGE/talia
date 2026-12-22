use crate::support;

use std::{
    fs,
    path::PathBuf,
    process::Command,
    sync::{
        Mutex, MutexGuard,
        atomic::{AtomicU64, Ordering},
    },
    thread,
    time::{Duration, Instant},
};
use talia::{symbolic, trace};

const MODEL: &str = "tests/fixtures/integration/memory-branching.tal";
const LINEAR_STRESS_MODEL: &str = "tests/fixtures/integration/scale-counter-stress.tal";
const SPILL_AT: (&str, &str) = ("TALIA_TEST_SPILL_AT_STATES", "1000");
static ENGINE_LOCK: Mutex<()> = Mutex::new(());
static TEMP_ID: AtomicU64 = AtomicU64::new(0);

struct TempRoot(PathBuf);

impl TempRoot {
    fn new() -> Self {
        let id = TEMP_ID.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("talia-memory-safety-{}-{id}", std::process::id()));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for TempRoot {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn engine_lock() -> MutexGuard<'static, ()> {
    ENGINE_LOCK
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

fn run(engine: &str, memory_mb: &str, extra: &[&str]) -> std::process::Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command.args([
        "check",
        MODEL,
        "--engine",
        engine,
        "--memory-limit",
        memory_mb,
        "--timeout",
        "10",
        "--json",
    ]);
    command.args(extra).output().unwrap()
}

fn clean_report(output: &std::process::Output, engine: &str) {
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(matches!(output.status.code(), Some(0 | 1)), "{text}");
    assert!(text.contains(&format!("\"engine\":\"{engine}\"")), "{text}");
    assert!(
        text.contains("\"actual\":") && !text.contains("memory budget of"),
        "{text}"
    );
}

#[test]
fn native_transient_frontier_larger_than_its_budget_stops_cleanly() {
    let _guard = engine_lock();
    clean_report(&run("native", "16", &["--workers", "4"]), "native");
}

#[cfg(unix)]
#[test]
fn ctrl_c_after_native_spill_removes_the_spill_directory() {
    let _guard = engine_lock();
    let root = TempRoot::new();
    let log = root.0.join("engine-log.jsonl");
    let mut child = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            LINEAR_STRESS_MODEL,
            "--engine",
            "native",
            "--workers",
            "2",
            "--memory-limit",
            "64",
            "--timeout",
            "120",
            "--json",
            "--exact",
            "--engine-log",
        ])
        .arg(&log)
        .env("XDG_CACHE_HOME", &root.0)
        .env(SPILL_AT.0, SPILL_AT.1)
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let cache = root.0.join("talia");
    let deadline = Instant::now() + Duration::from_secs(30);
    loop {
        let spilled = fs::read_dir(&cache).is_ok_and(|entries| {
            entries.filter_map(Result::ok).any(|entry| {
                entry
                    .file_name()
                    .to_string_lossy()
                    .starts_with("native-spill-")
            })
        });
        if spilled {
            break;
        }
        if let Some(status) = child.try_wait().unwrap() {
            panic!("native run exited before spilling: {status}");
        }
        assert!(Instant::now() < deadline, "native run did not spill in 30s");
        thread::sleep(Duration::from_millis(25));
    }
    // SAFETY: the child PID is live and belongs to this test.
    assert_eq!(
        unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGINT) },
        0
    );
    let output = child.wait_with_output().unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(130), "{text}");
    assert!(
        fs::read_dir(&cache).is_ok_and(|mut entries| entries.next().is_none()),
        "spill directory survived Ctrl-C: {}",
        cache.display()
    );
    let events = fs::read_to_string(&log).unwrap();
    let spills: Vec<serde_json::Value> = events
        .lines()
        .filter_map(|line| serde_json::from_str(line).ok())
        .filter(|event: &serde_json::Value| event["event"] == "spill")
        .collect();
    assert_eq!(
        spills.len(),
        1,
        "the run did not spill one time: {spills:?}"
    );
    assert_eq!(spills[0]["states"].to_string(), SPILL_AT.1, "{}", spills[0]);
}

mod bound;
#[cfg(feature = "test-hooks")]
mod decision;
#[cfg(feature = "test-hooks")]
mod estimate;
mod over_budget;
mod reports;
#[cfg(feature = "test-hooks")]
mod spill_causes;
#[cfg(feature = "test-hooks")]
mod stop_note;
mod tool_apalache;
mod tool_tlc;
mod tool_z3;
