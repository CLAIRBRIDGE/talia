use serde_json::Value;
use std::process::Command;

const ANSWERS: &str = "tests/fixtures/live_cov/atoms_parallel/answers.tal";
const FIRST_ERROR: &str = "tests/fixtures/live_cov/atoms_parallel/first_error.tal";

struct Run {
    code: Option<i32>,
    report: Value,
    threads: Vec<u64>,
    pass: Vec<Value>,
    stderr: String,
}

fn run(model: &str, workers: &str) -> Run {
    run_with(model, workers, &[], &[])
}

fn run_with(model: &str, workers: &str, extra: &[&str], settings: &[(&str, &str)]) -> Run {
    static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let keep = std::env::var_os("TALIA_TEST_KEEP_LOGS").map(std::path::PathBuf::from);
    let stem = format!(
        "talia-atoms-par-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    );
    let folder = keep.clone().unwrap_or_else(std::env::temp_dir);
    let log = folder.join(format!("{stem}.jsonl"));
    let profile = folder.join(format!("{stem}.profile.json"));
    let started = std::time::Instant::now();
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args([
            "check",
            model,
            "--json",
            "--engine",
            "native",
            "--no-assumption-check",
            "--workers",
            workers,
        ])
        .args([
            "--memory-limit",
            "2048",
            "--engine-log",
            log.to_str().unwrap(),
        ])
        .args(if extra.contains(&"--timeout") {
            &[][..]
        } else {
            &["--timeout", "120"][..]
        })
        .args(extra)
        .env_remove("TALIA_TEST_SEEN_STOP")
        .envs(settings.iter().copied())
        .current_dir(env!("CARGO_MANIFEST_DIR"));
    if keep.is_some() {
        command
            .arg("--engine-log-counters")
            .arg("--profile")
            .arg(&profile);
    }
    let output = command.output().unwrap();
    if keep.is_some() {
        let case = serde_json::json!({
            "model": model,
            "workers": workers,
            "extra": extra,
            "settings": settings,
            "code": output.status.code(),
            "wall_ms": started.elapsed().as_millis() as u64,
        });
        std::fs::write(folder.join(format!("{stem}.case.json")), case.to_string()).unwrap();
    }
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    let report: Value =
        serde_json::from_str(&text).unwrap_or_else(|error| panic!("{error}: {text}"));
    let events = std::fs::read_to_string(&log).unwrap_or_default();
    if keep.is_none() {
        let _ = std::fs::remove_file(&log);
    }
    let threads = events
        .lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .filter(|event| event["event"] == "atoms_threads")
        .filter_map(|event| event["threads"].as_u64())
        .collect();
    let pass = events
        .lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .filter(|event| event["event"] == "atoms_pass")
        .collect();
    Run {
        code: output.status.code(),
        report,
        threads,
        pass,
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

fn clean(value: &Value) -> Value {
    match value {
        Value::Object(map) => Value::Object(
            map.iter()
                .filter(|(key, _)| key.as_str() != "elapsed_ms" && key.as_str() != "optimize")
                .map(|(key, value)| (key.clone(), clean(value)))
                .collect(),
        ),
        Value::Array(items) => Value::Array(items.iter().map(clean).collect()),
        other => other.clone(),
    }
}

fn job<'a>(run: &'a Run, property: &str) -> &'a Value {
    run.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .unwrap_or_else(|| panic!("no job {property}"))
}

#[test]
fn the_answers_do_not_depend_on_the_workers() {
    let single = run(ANSWERS, "1");
    assert_eq!(
        single.threads,
        [1, 1],
        "one worker evaluates the atoms on one thread"
    );
    for property in ["reaches_end", "returns_to_hundred"] {
        assert_eq!(
            job(&single, property)["actual"],
            "Counterexample",
            "{property}"
        );
    }
    for workers in ["2", "4", "8"] {
        for round in 0..2 {
            let many = run(ANSWERS, workers);
            let want = workers.parse::<u64>().unwrap().min(5);
            assert_eq!(
                many.threads,
                [want, want],
                "{workers} workers, round {round}: threads of the atoms (one call for each property)"
            );
            assert_eq!(many.code, single.code, "{workers} workers: exit code");
            assert_eq!(
                clean(&many.report),
                clean(&single.report),
                "{workers} workers, round {round}: the report"
            );
        }
    }
}

#[test]
fn the_first_failing_state_gives_the_error() {
    let single = run(FIRST_ERROR, "1");
    let error = job(&single, "reaches")["error"]
        .as_str()
        .expect("an error")
        .to_string();
    assert!(
        error.contains("list index is out of range"),
        "the single thread: {error}"
    );
    for workers in ["2", "4", "8"] {
        for round in 0..3 {
            let many = run(FIRST_ERROR, workers);
            assert_eq!(
                job(&many, "reaches")["error"].as_str(),
                Some(error.as_str()),
                "{workers} workers, round {round}"
            );
            assert_eq!(
                clean(&many.report),
                clean(&single.report),
                "{workers} workers, round {round}: the report"
            );
        }
    }
}

const STOP_HOLDS: &str = "tests/fixtures/live_cov/atoms_parallel/stop_holds.tal";
const TINY: &str = "tests/fixtures/live_cov/atoms_parallel/tiny.tal";

#[cfg(unix)]
#[test]
fn a_stop_inside_the_parallel_pass_never_gives_holds() {
    let control = run(STOP_HOLDS, "8");
    assert_eq!(
        job(&control, "stays_nonnegative")["actual"],
        "Holds",
        "{}",
        control.report
    );
    assert_eq!(
        control.threads,
        [3],
        "the pass takes three threads for three runs"
    );
    assert_eq!(control.pass.len(), 1, "one pass: {:?}", control.pass);
    assert_eq!(
        (
            control.pass[0]["runs"].as_u64(),
            control.pass[0]["runs_done"].as_u64(),
            &control.pass[0]["column"]
        ),
        (Some(3), Some(3), &Value::from("complete")),
        "a pass that is not stopped evaluates every run and returns its column"
    );
    let cases: [(&[&str], &str, i32, &str, Option<&str>); 3] = [
        (&["--timeout", "8"], "Q2:10000", 1, "Timeout", None),
        (
            &["--max-millis", "8000", "--timeout", "120"],
            "Q2:10000",
            1,
            "NotChecked",
            Some("budget exhausted"),
        ),
        (
            &["--timeout", "120"],
            "Q2:interrupt",
            130,
            "ToolError",
            Some("interrupted"),
        ),
    ];
    for (extra, stop, code, actual, reason) in cases {
        for workers in ["2", "8"] {
            let what = format!("{extra:?} {stop}, {workers} workers");
            let started = std::time::Instant::now();
            let found = run_with(
                STOP_HOLDS,
                workers,
                extra,
                &[("TALIA_TEST_SEEN_STOP", stop)],
            );
            assert!(
                started.elapsed() < std::time::Duration::from_secs(100),
                "{what}: the run hung"
            );
            assert!(
                !found.threads.is_empty(),
                "{what}: the stop came before the pass: the test shows nothing"
            );
            assert_eq!(found.pass.len(), 1, "{what}: one pass: {:?}", found.pass);
            let pass = &found.pass[0];
            assert!(
                pass["runs_done"].as_u64().unwrap() < pass["runs"].as_u64().unwrap(),
                "{what}: the pass evaluated every run in spite of the stop: {pass}"
            );
            assert_eq!(
                pass["column"], "none",
                "{what}: a stopped pass returned a column: {pass}"
            );
            let temporal = job(&found, "stays_nonnegative");
            assert_ne!(
                temporal["actual"],
                "Holds",
                "{what}: after {:?}, threads {:?}: {}",
                started.elapsed(),
                found.threads,
                found.report
            );
            assert_eq!(
                found.code,
                Some(code),
                "{what}: exit code: {}",
                found.report
            );
            assert_eq!(temporal["actual"], actual, "{what}: {temporal}");
            if let Some(reason) = reason {
                assert_eq!(temporal["reason"], reason, "{what}: {temporal}");
            }
        }
    }
}

#[test]
fn more_workers_than_runs_take_one_thread_for_each_run() {
    let tiny = run(TINY, "1");
    assert_eq!(tiny.threads, [1, 1]);
    for workers in ["8", "28"] {
        let many = run(TINY, workers);
        assert_eq!(many.threads, [1, 1], "{workers} workers on one run");
        assert_eq!(
            clean(&many.report),
            clean(&tiny.report),
            "{workers} workers: the report"
        );
    }
    let single = run(ANSWERS, "1");
    for workers in ["28", "64"] {
        let many = run(ANSWERS, workers);
        assert_eq!(many.threads, [5, 5], "{workers} workers on five runs");
        assert_eq!(
            clean(&many.report),
            clean(&single.report),
            "{workers} workers: the report"
        );
    }
    let wide = run(STOP_HOLDS, "64");
    assert_eq!(wide.threads, [3], "64 workers on three runs");
    assert_eq!(job(&wide, "stays_nonnegative")["actual"], "Holds");
}

const INTERNAL_ERROR_EXIT: i32 = talia::panic_net::INTERNAL_ERROR_EXIT;

#[test]
fn a_panic_in_an_atoms_thread_gives_one_internal_error() {
    for workers in ["1", "2", "8"] {
        let what = format!("{workers} workers");
        let found = run_with(
            STOP_HOLDS,
            workers,
            &[],
            &[("TALIA_TEST_SEEN_STOP", "Q2:panic")],
        );
        assert_eq!(
            found.code,
            Some(INTERNAL_ERROR_EXIT),
            "{what}: {}",
            found.report
        );
        let temporal = job(&found, "stays_nonnegative");
        assert_eq!(temporal["actual"], "ToolError", "{what}: {temporal}");
        let error = temporal["error"].as_str().unwrap_or_default();
        assert!(error.contains("internal error"), "{what}: {error}");
        assert!(
            error.contains("test panic in phase Q"),
            "{what}: the message does not name the panic: {error}"
        );
        assert_eq!(found.pass.len(), 1, "{what}: one pass: {:?}", found.pass);
        let pass = &found.pass[0];
        assert_eq!(
            (pass["panicked"].as_bool(), &pass["column"]),
            (Some(true), &Value::from("none")),
            "{what}: {pass}"
        );
        assert!(
            pass["runs_done"].as_u64().unwrap() < pass["runs"].as_u64().unwrap(),
            "{what}: {pass}"
        );
        assert_eq!(
            found.stderr.matches("test panic in phase Q").count(),
            1,
            "{what}: the panic is printed once: {}",
            found.stderr
        );
    }
}
