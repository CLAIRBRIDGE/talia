use super::*;

#[cfg(feature = "test-hooks")]
mod constraints;
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[cfg(feature = "test-hooks")]
mod memory_growth;
#[cfg(unix)]
mod query_signal;

const LONG_ENCODING: &str = include_str!("../../../fixtures/stops/long_encoding.tal");

const MANY_LISTS: &str = "state seq: List(Int)\ninit {\n  choose s in {l in list.bounded({1, 2, 3, 4, 5}, 8) | l.size >= 1} { seq = s }\n}\nstep { next {} }\ninvariant short { seq.size <= 8 }\nspec main {}\n";

fn no_z3(test: &str) -> bool {
    support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test)
}

fn assert_quick(elapsed: Duration, seconds: u64, output: &Output) {
    let text = text(output);
    assert!(
        elapsed < Duration::from_secs(seconds),
        "{elapsed:?}: {text}"
    );
}

const TIMEOUT_ERROR: &str =
    "encoding timeout after 1 seconds: talia stopped building the SMT query";

fn start(directory: &Path, source: &str, extra: &[&str]) -> std::process::Child {
    start_report(directory, source, extra, &["--json"])
}

fn start_report(
    directory: &Path,
    source: &str,
    extra: &[&str],
    format: &[&str],
) -> std::process::Child {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", "--engine", "symbolic", "--length", "1"])
        .args(format)
        .args(extra)
        .arg(model(directory, "long.tal", source))
        .stdout(fs::File::create(directory.join("stdout")).unwrap())
        .stderr(fs::File::create(directory.join("stderr")).unwrap())
        .spawn()
        .unwrap()
}

fn finish(directory: &Path, mut child: std::process::Child, limit: Duration) -> (Output, Duration) {
    let started = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if started.elapsed() > limit {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!(
                "the run did not end within {limit:?}: {}",
                fs::read_to_string(directory.join("stderr")).unwrap_or_default()
            );
        }
        thread::sleep(Duration::from_millis(50));
    };
    let output = Output {
        status,
        stdout: fs::read(directory.join("stdout")).unwrap(),
        stderr: fs::read(directory.join("stderr")).unwrap(),
    };
    (output, started.elapsed())
}

fn job(output: &Output, property: &str) -> Value {
    let report: Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", text(output)));
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == property)
        .unwrap_or_else(|| panic!("no job {property}: {}", text(output)))
        .clone()
}

#[test]
fn a_long_encoding_ends_at_the_timeout() {
    if no_z3("a_long_encoding_ends_at_the_timeout") {
        return;
    }
    let temporary = TempDir::new("encoding-timeout");
    let child = start(&temporary.0, LONG_ENCODING, &["--timeout", "1"]);
    let (output, elapsed) = finish(&temporary.0, child, Duration::from_secs(30));
    assert_quick(elapsed, 5, &output);
    assert_stopped(&output, "member", "Timeout");
    let job = job(&output, "member");
    assert_eq!(job["error"], TIMEOUT_ERROR, "{job}");
}

fn long_encoding_at_200_mb(
    name: &str,
    separate_z3: Option<&std::ffi::OsStr>,
) -> (Output, Vec<Value>) {
    let temporary = TempDir::new(name);
    let log = temporary.0.join("engine.jsonl");
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    match separate_z3 {
        Some(z3) => command.env("TALIA_Z3", z3),
        None => command.env_remove("TALIA_Z3"),
    };
    let child = command
        .args(["check", "--engine", "symbolic", "--length", "1", "--json"])
        .args(["--timeout", "120", "--memory-limit", "200"])
        .arg("--engine-log")
        .arg(&log)
        .arg(model(&temporary.0, "long.tal", LONG_ENCODING))
        .stdout(fs::File::create(temporary.0.join("stdout")).unwrap())
        .stderr(fs::File::create(temporary.0.join("stderr")).unwrap())
        .spawn()
        .unwrap();
    let output = finish(&temporary.0, child, Duration::from_secs(60)).0;
    let events = fs::read_to_string(&log)
        .unwrap_or_else(|error| panic!("cannot read engine log: {error}\n{}", text(&output)))
        .lines()
        .filter(|line| !line.trim().is_empty())
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    (output, events)
}

#[test]
fn a_long_encoding_ends_at_the_memory_limit() {
    if no_z3("a_long_encoding_ends_at_the_memory_limit") {
        return;
    }
    const MIB: u64 = 1024 * 1024;
    const LIMIT_MB: u64 = 200;
    const HARD_MB: u64 = 264;
    let (output, events) = long_encoding_at_200_mb("encoding-memory", None);
    let member = job(&output, "member");
    match member["actual"].as_str() {
        Some("Timeout") => {
            assert_stopped(&output, "member", "Timeout");
            assert_eq!(member["matched"], false, "{member}");
            assert_eq!(
                member["error"], "Z3 exceeded its memory limit of 200 MB",
                "{member}"
            );
            assert!(
                events
                    .iter()
                    .all(|event| event["event"] != "memory_hard_stop"),
                "soft Timeout must not emit memory_hard_stop: {events:?}"
            );
            let soft = events
                .iter()
                .find(|event| event["event"] == "symbolic_memory_stop")
                .unwrap_or_else(|| panic!("no symbolic_memory_stop event: {events:?}"));
            assert_eq!(soft["hard_stop_enabled"], true, "{soft}");
            assert_eq!(soft["limit_bytes"], LIMIT_MB * MIB, "{soft}");
            assert!(
                soft["resident_bytes"]
                    .as_u64()
                    .is_some_and(|resident| resident > LIMIT_MB * MIB),
                "soft stop did not cross {LIMIT_MB} MiB: {soft}"
            );
        }
        Some("ToolError") => {
            assert_stopped(&output, "member", "ToolError");
            assert_eq!(member["matched"], false, "{member}");
            assert_eq!(member["reason"], "memory limit", "{member}");
            let error = member["error"].as_str().unwrap_or_default();
            let megabytes = error
                .strip_prefix("the run stopped at its memory limit: resident memory ")
                .and_then(|rest| {
                    rest.strip_suffix(
                        " MB is over the limit of 200 MB; the work in progress did not stop before \
                         the hard limit of 264 MB (or within 60 s), so Talia ended the run at once \
                         and no job has a result; raise --memory-limit",
                    )
                })
                .unwrap_or_else(|| panic!("unexpected ToolError message: {member}"));
            assert!(
                megabytes.parse::<u64>().is_ok_and(|size| size >= HARD_MB),
                "hard stop resident {megabytes} MB < {HARD_MB} MB: {member}"
            );
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(stderr.contains(error), "stderr missing hard stop: {stderr}");
            let report: Value = serde_json::from_slice(&output.stdout).unwrap();
            let all_jobs = report["jobs"].as_array().unwrap();
            assert!(!all_jobs.is_empty(), "{report}");
            for entry in all_jobs {
                assert_eq!(entry["actual"], "ToolError", "{entry}");
                assert_eq!(entry["matched"], false, "{entry}");
                assert_eq!(entry["reason"], "memory limit", "{entry}");
                assert_eq!(entry["error"], error, "{entry}");
            }
            let hard = events
                .iter()
                .find(|event| event["event"] == "memory_hard_stop")
                .unwrap_or_else(|| panic!("no memory_hard_stop event: {events:?}"));
            assert_eq!(hard["limit_mb"], LIMIT_MB, "{hard}");
            assert_eq!(hard["hard_bytes"], HARD_MB * MIB, "{hard}");
            assert!(
                hard["resident_bytes"]
                    .as_u64()
                    .is_some_and(|resident| resident > HARD_MB * MIB),
                "hard stop did not cross {HARD_MB} MiB: {hard}"
            );
            let exit = events
                .iter()
                .find(|event| event["event"] == "exit_check")
                .unwrap_or_else(|| panic!("no exit_check event: {events:?}"));
            assert_eq!(exit["last_resort"], true, "{exit}");
            assert_eq!(exit["leftovers"], 0, "{exit}");
        }
        other => panic!(
            "unexpected member outcome {other:?}: {member}\n{}",
            text(&output)
        ),
    }
}

#[test]
fn a_long_encoding_with_a_separate_z3_ends_the_run_at_the_memory_limit() {
    let Some(z3) =
        std::env::var_os("TALIA_Z3").or_else(|| std::env::var_os("TALIA_TEST_Z3_FALLBACK"))
    else {
        return;
    };
    let (output, _) = long_encoding_at_200_mb("encoding-memory-separate", Some(&z3));
    assert_stopped(&output, "member", "ToolError");
    let job = job(&output, "member");
    let error = job["error"].as_str().unwrap();
    let megabytes = error
        .strip_prefix("the run stopped at its memory limit: resident memory ")
        .and_then(|rest| rest.strip_suffix(" MB is over the limit of 200 MB; raise --memory-limit"))
        .unwrap_or_else(|| panic!("{job}"));
    assert!(
        megabytes.parse::<u64>().is_ok_and(|size| size >= 200),
        "{job}"
    );
}

#[test]
fn fallback_watches_talia_memory_while_building_solver_text() {
    let Some(fallback) = std::env::var_os("TALIA_TEST_Z3_FALLBACK") else {
        return;
    };
    let temporary = TempDir::new("fallback-memory");
    let child = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TALIA_Z3", fallback)
        .args([
            "check",
            "--engine",
            "symbolic",
            "--length",
            "1",
            "--json",
            "--timeout",
            "120",
            "--memory-limit",
            "200",
            "--engine-log-counters",
        ])
        .arg("--engine-log")
        .arg(temporary.0.join("engine.jsonl"))
        .arg("--profile")
        .arg(temporary.0.join("profile.json"))
        .arg(model(&temporary.0, "long.tal", LONG_ENCODING))
        .stdout(fs::File::create(temporary.0.join("stdout")).unwrap())
        .stderr(fs::File::create(temporary.0.join("stderr")).unwrap())
        .spawn()
        .unwrap();
    let (output, _) = finish(&temporary.0, child, Duration::from_secs(60));
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    let member = job(&output, "member");
    assert_eq!(member["reason"], "memory limit", "{member}");
    assert!(
        member["error"]
            .as_str()
            .unwrap()
            .contains("resident memory"),
        "{member}"
    );
}

#[test]
fn a_symbolic_check_stops_at_the_run_deadline() {
    let temporary = TempDir::new("symbolic-deadline");
    let child = start(&temporary.0, LONG_ENCODING, &["--max-millis", "50"]);
    let (output, elapsed) = finish(&temporary.0, child, Duration::from_secs(15));
    assert_quick(elapsed, 5, &output);
    assert_stopped(&output, "member", "Timeout");
    let job = job(&output, "member");
    assert_eq!(
        job["error"], "Z3 timeout: the check reached --max-millis",
        "{job}"
    );
}

#[test]
fn a_long_encoding_ends_at_sigterm() {
    if no_z3("a_long_encoding_ends_at_sigterm") {
        return;
    }
    let temporary = TempDir::new("encoding-sigterm");
    let child = start(&temporary.0, LONG_ENCODING, &["--timeout", "120"]);
    thread::sleep(Duration::from_secs(2));
    // SAFETY: this sends SIGTERM to the spawned talia process only.
    assert_eq!(
        unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGTERM) },
        0
    );
    let (output, elapsed) = finish(&temporary.0, child, Duration::from_secs(30));
    assert_quick(elapsed, 15, &output);
    assert_eq!(output.status.code(), Some(130), "{}", text(&output));
    let job = job(&output, "member");
    assert_eq!(job["actual"], "ToolError", "{job}");
    assert_eq!(job["matched"], false, "{job}");
    assert_eq!(job["reason"], "interrupted", "{job}");
}

#[test]
fn a_long_encoding_leaves_structural_coverage_incomplete() {
    if no_z3("a_long_encoding_leaves_structural_coverage_incomplete") {
        return;
    }
    let temporary = TempDir::new("encoding-coverage");
    let child = start(&temporary.0, LONG_ENCODING, &["--timeout", "1"]);
    let (output, _) = finish(&temporary.0, child, Duration::from_secs(30));
    let structural = job(&output, "<structural>");
    let reason = "runtime-error coverage incomplete for: member";
    assert_eq!(structural["actual"], "NotChecked", "{structural}");
    assert_eq!(structural["matched"], false, "{structural}");
    assert_eq!(structural["reason"], reason, "{structural}");

    let child = start_report(&temporary.0, LONG_ENCODING, &["--timeout", "1"], &[]);
    let (output, _) = finish(&temporary.0, child, Duration::from_secs(30));
    let stdout = String::from_utf8_lossy(&output.stdout);
    let lines: Vec<_> = stdout.lines().collect();
    assert!(
        lines.windows(2).any(|pair| pair[0]
            .contains("types and ranges: expected Holds, got NotChecked")
            && pair[1].trim() == reason),
        "{stdout}"
    );
}

#[test]
fn list_bounded_over_the_enumeration_limit_is_refused() {
    if no_z3("list_bounded_over_the_enumeration_limit_is_refused") {
        return;
    }
    let temporary = TempDir::new("many-lists");
    let child = start(&temporary.0, MANY_LISTS, &["--timeout", "60"]);
    let (output, elapsed) = finish(&temporary.0, child, Duration::from_secs(30));
    assert_quick(elapsed, 10, &output);
    assert_stopped(&output, "short", "ToolError");
    let job = job(&output, "short");
    let error = job["error"].as_str().unwrap();
    assert!(
        error.contains(
            "not supported on --engine symbolic yet: list.bounded with 5 values and length up to 8 has more than 10001 lists"
        ),
        "{error}"
    );
}

#[test]
fn each_symbolic_job_logs_its_time_its_queries_and_its_bytes() {
    if no_z3("each_symbolic_job_logs_its_time_its_queries_and_its_bytes") {
        return;
    }
    let temporary = TempDir::new("z3-job-log");
    let log = temporary.0.join("engine.jsonl");
    let log_arg = log.to_string_lossy().to_string();
    let source = LONG_ENCODING.replace("0..3000", "0..40");
    let child = start(
        &temporary.0,
        &source,
        &["--timeout", "120", "--engine-log", &log_arg],
    );
    let (output, _) = finish(&temporary.0, child, Duration::from_secs(120));
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let events: Vec<Value> = fs::read_to_string(&log)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let named = |name: &str| {
        events
            .iter()
            .filter(|event| event["event"] == name)
            .collect::<Vec<_>>()
    };
    let (starts, ends, queries) = (
        named("symbolic_job"),
        named("symbolic_job_end"),
        named("z3_query"),
    );
    assert_eq!(starts.len(), 2, "{events:?}");
    assert_eq!(ends.len(), starts.len(), "{events:?}");
    for (start, end) in starts.iter().zip(&ends) {
        assert_eq!(start["property"], end["property"], "{events:?}");
        let ms = end["ms"].as_f64().unwrap();
        let z3_ms = end["z3_ms"].as_f64().unwrap();
        let talia_ms = end["talia_ms"].as_f64().unwrap();
        assert!(z3_ms <= ms + 0.01, "{end}");
        assert!((z3_ms + talia_ms - ms).abs() < 0.01, "{end}");
    }
    let sum = |field: &str, of: &[&Value]| {
        of.iter()
            .map(|event| event[field].as_u64().unwrap())
            .sum::<u64>()
    };
    assert_eq!(sum("queries", &ends), queries.len() as u64, "{events:?}");
    assert_eq!(
        sum("sent_bytes", &ends),
        sum("sent_bytes", &queries),
        "{events:?}"
    );
}
