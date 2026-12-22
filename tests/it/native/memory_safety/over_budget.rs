#![cfg(target_os = "linux")]

use super::{TempRoot, engine_lock};
use serde_json::Value;
use std::{
    collections::{HashMap, HashSet},
    fs::{self, File},
    process::Command,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    thread,
    time::{Duration, Instant},
};

const DIR: &str = "tests/fixtures/memory_over_budget";

fn hard_limit_mb(limit_mb: u64) -> u64 {
    limit_mb + (limit_mb / 4).max(64)
}

struct Run {
    code: Option<i32>,
    report: Value,
    stderr: String,
    peak_mb: u64,
    secs: f64,
    seen: HashSet<(u32, u64)>,
}

fn process_table() -> HashMap<u32, (u32, u64)> {
    let mut table = HashMap::new();
    for entry in fs::read_dir("/proc").into_iter().flatten().flatten() {
        let Some(pid) = entry
            .file_name()
            .to_str()
            .and_then(|name| name.parse::<u32>().ok())
        else {
            continue;
        };
        let Ok(stat) = fs::read_to_string(entry.path().join("stat")) else {
            continue;
        };
        let Some(rest) = stat.rsplit_once(')').map(|(_, rest)| rest) else {
            continue;
        };
        let fields: Vec<&str> = rest.split_whitespace().collect();
        if let (Some(parent), Some(start)) = (fields.get(1), fields.get(19))
            && let (Ok(parent), Ok(start)) = (parent.parse(), start.parse())
        {
            table.insert(pid, (parent, start));
        }
    }
    table
}

fn descendants(root: u32) -> HashSet<(u32, u64)> {
    let table = process_table();
    let mut found = HashSet::new();
    let mut frontier = vec![root];
    while let Some(parent) = frontier.pop() {
        for (&pid, &(ppid, start)) in &table {
            if ppid == parent && found.insert((pid, start)) {
                frontier.push(pid);
            }
        }
    }
    found
}

#[expect(
    clippy::zombie_processes,
    reason = "wait4 reaps the child and returns its peak RSS"
)]
fn run(engine: &str, model: &str, limit_mb: u64, args: &[&str]) -> Run {
    let root = TempRoot::new();
    let (out, err) = (root.0.join("stdout"), root.0.join("stderr"));
    let started = Instant::now();
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args(["check", &format!("{DIR}/{model}"), "--engine", engine])
        .args(["--memory-limit", &limit_mb.to_string(), "--json"])
        .args(args)
        .env("XDG_CACHE_HOME", &root.0);
    let child = command
        .stdout(File::create(&out).unwrap())
        .stderr(File::create(&err).unwrap())
        .spawn()
        .unwrap();
    let pid = child.id();
    let done = Arc::new(AtomicBool::new(false));
    let watcher = {
        let done = Arc::clone(&done);
        thread::spawn(move || {
            let mut seen = HashSet::new();
            while !done.load(Ordering::Relaxed) {
                seen.extend(descendants(pid));
                thread::sleep(Duration::from_millis(25));
            }
            seen
        })
    };
    let mut status = 0;
    let mut usage = std::mem::MaybeUninit::<libc::rusage>::zeroed();
    // SAFETY: wait4 on our own child writes the status and its resource usage.
    let waited = unsafe { libc::wait4(pid as libc::pid_t, &mut status, 0, usage.as_mut_ptr()) };
    assert_eq!(waited, pid as libc::pid_t);
    let secs = started.elapsed().as_secs_f64();
    done.store(true, Ordering::Relaxed);
    let seen = watcher.join().unwrap();
    // SAFETY: wait4 returned the child, so it wrote `usage`.
    let peak_kb = unsafe { usage.assume_init() }.ru_maxrss as u64;
    let stdout = fs::read(&out).unwrap();
    let stderr = String::from_utf8_lossy(&fs::read(&err).unwrap()).into_owned();
    let report = serde_json::from_slice(&stdout)
        .unwrap_or_else(|error| panic!("{error}: {}{stderr}", String::from_utf8_lossy(&stdout)));
    Run {
        code: libc::WIFEXITED(status).then(|| libc::WEXITSTATUS(status)),
        report,
        stderr,
        peak_mb: peak_kb / 1024,
        secs,
        seen,
    }
}

fn assert_no_orphan(run: &Run) {
    let deadline = Instant::now() + Duration::from_secs(3);
    loop {
        let table = process_table();
        let alive: Vec<_> = run
            .seen
            .iter()
            .filter(|(pid, start)| table.get(pid).is_some_and(|&(_, now)| now == *start))
            .collect();
        if alive.is_empty() {
            return;
        }
        assert!(
            Instant::now() < deadline,
            "processes left behind by the run: {alive:?}"
        );
        thread::sleep(Duration::from_millis(100));
    }
}

fn job<'r>(run: &'r Run, property: &str) -> &'r Value {
    run.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .unwrap_or_else(|| panic!("no job {property}: {}", run.report))
}

fn assert_over_budget(run: &Run, engine: &str, property: &str, actual: &str, limit_mb: u64) {
    let text = format!("{} {}", run.report, run.stderr);
    assert_eq!(run.code, Some(1), "{text}");
    let job = job(run, property);
    assert_eq!(job["actual"], actual, "{text}");
    assert_ne!(job["matched"], true, "{text}");
    assert_no_orphan(run);
    let hard = hard_limit_mb(limit_mb);
    println!(
        "OVER-BUDGET {engine} | limit {limit_mb} MB | {actual}: {} | peak {} MB | x{:.2} | {:.1} s",
        job["error"].as_str().unwrap_or("-"),
        run.peak_mb,
        run.peak_mb as f64 / limit_mb as f64,
        run.secs
    );
    assert!(
        run.peak_mb <= hard,
        "{engine}: peak {} MB over the hard limit of {hard} MB (limit {limit_mb} MB)",
        run.peak_mb
    );
}

fn assert_native_stop(run: &Run, limit_mb: u64) {
    assert_over_budget(run, "native", "bounded", "ToolError", limit_mb);
    let job = job(run, "bounded");
    assert_eq!(job["reason"], "memory limit", "{}", run.report);
    let error = job["error"].as_str().unwrap();
    assert!(
        error.contains(&format!("is over the limit of {limit_mb} MB")),
        "{error}"
    );
}

#[test]
fn native_model_over_its_budget_stops_with_the_memory_limit_error() {
    if !talia::test_tools::own_process::proceed(
        module_path!(),
        "native_model_over_its_budget_stops_with_the_memory_limit_error",
    ) {
        return;
    }
    let _guard = engine_lock();
    let run = run("native", "native_branching.tal", 64, &["--timeout", "30"]);
    assert_native_stop(&run, 64);
}

#[test]
fn two_native_processes_each_stop_at_their_own_limit() {
    if !talia::test_tools::own_process::proceed(
        module_path!(),
        "two_native_processes_each_stop_at_their_own_limit",
    ) {
        return;
    }
    let _guard = engine_lock();
    let first = thread::spawn(|| run("native", "native_branching.tal", 64, &["--timeout", "30"]));
    let second = thread::spawn(|| run("native", "native_branching.tal", 96, &["--timeout", "30"]));
    let (first, second) = (first.join().unwrap(), second.join().unwrap());
    assert_native_stop(&first, 64);
    assert_native_stop(&second, 96);
    println!(
        "OVER-BUDGET parallel | peaks {} MB + {} MB = {} MB for limits 64 + 96 MB",
        first.peak_mb,
        second.peak_mb,
        first.peak_mb + second.peak_mb
    );
    assert!(
        first.peak_mb + second.peak_mb > 64,
        "the two runs together held no more than one limit"
    );
}

mod tool_tlc {
    use super::*;
    use crate::support;
    use talia::trace;

    #[test]
    fn tlc_model_over_its_budget_ends_inconclusive_before_its_timeout() {
        if !talia::test_tools::own_process::proceed(
            module_path!(),
            "tlc_model_over_its_budget_ends_inconclusive_before_its_timeout",
        ) {
            return;
        }
        let _guard = engine_lock();
        if support::skip_without(
            "TLC",
            trace::discover().is_ok(),
            "tlc_model_over_its_budget_ends_inconclusive_before_its_timeout",
        ) {
            return;
        }
        let run = run("tlc", "tlc_subsets.tal", 256, &["--timeout", "40"]);
        assert_over_budget(&run, "tlc", "counted", "Timeout", 256);
        assert!(run.secs < 20.0, "TLC ran {:.1} s", run.secs);
        assert_eq!(
            job(&run, "counted")["error"],
            "TLC exceeded its memory limit of 256 MB",
            "{}",
            run.report
        );
    }
}

mod tool_z3 {
    use super::*;
    use crate::support;
    use talia::symbolic;

    #[test]
    fn z3_model_over_its_budget_reports_its_memory_limit() {
        if !talia::test_tools::own_process::proceed(
            module_path!(),
            "z3_model_over_its_budget_reports_its_memory_limit",
        ) {
            return;
        }
        let _guard = engine_lock();
        if support::skip_without(
            "Z3",
            symbolic::solver::discover().is_ok(),
            "z3_model_over_its_budget_reports_its_memory_limit",
        ) {
            return;
        }
        let run = run(
            "symbolic",
            "z3_products.tal",
            64,
            &["--length", "5", "--timeout", "30"],
        );
        assert_over_budget(&run, "z3", "never_small", "Timeout", 64);
        assert_eq!(
            job(&run, "never_small")["error"],
            "Z3 exceeded its memory limit of 64 MB",
            "{}",
            run.report
        );
    }
}

mod tool_apalache {
    use super::*;
    use talia::trace;

    #[test]
    fn apalache_model_over_its_budget_reports_its_memory_limit() {
        if !talia::test_tools::own_process::proceed(
            module_path!(),
            "apalache_model_over_its_budget_reports_its_memory_limit",
        ) {
            return;
        }
        let _guard = engine_lock();
        let name = "apalache_model_over_its_budget_reports_its_memory_limit";
        talia::test_tools::require_tool("Apalache", trace::discover_apalache(), name);
        if let Some(note) = trace::apalache_memory_note() {
            panic!("{name}: required Apalache memory scope is unavailable: {note}");
        }
        let run = run(
            "apalache",
            "apalache_sets.tal",
            2048,
            &["--length", "4", "--timeout", "120"],
        );
        assert_over_budget(&run, "apalache", "sized", "Timeout", 2048);
        assert_eq!(
            job(&run, "sized")["error"],
            "Apalache exceeded its memory limit of 2048 MB",
            "{}",
            run.report
        );
        assert!(
            !run.stderr.contains("built-in Z3 memory is not enforced"),
            "{}",
            run.stderr
        );
    }
}
