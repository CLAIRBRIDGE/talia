use super::*;

const LIMIT_MB: u64 = 512;
const HARD_MB: u64 = 640;
const MIB: u64 = 1024 * 1024;
#[cfg(target_os = "linux")]
const OUTSIDE_CAP_MB: u64 = 1536;
const DECISION_BOUND_MB: u64 = 1024;
#[cfg(target_os = "linux")]
const PEAK_BOUND_MB: u64 = 1024;
#[cfg(target_os = "linux")]
const EXIT_AFTER_HARD: Duration = Duration::from_secs(5);
const TINY: &str = "state x: 0..1\ninit { x = 0 }\naction flip { next { x' = 1 - x } }\nstep { flip }\ninvariant ok { x <= 1 }\nspec main {}\n";
const TWO_JOBS: &str = "state x: 0..1\ninit { x = 0 }\naction flip { next { x' = 1 - x } }\nstep { flip }\ninvariant ok_a { x <= 1 }\ninvariant ok_b { x >= 0 }\nspec main {}\n";

#[cfg(target_os = "linux")]
fn resident_mb(pid: u32) -> Option<u64> {
    let status = fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    let line = status.lines().find(|line| line.starts_with("VmRSS:"))?;
    Some(line.split_whitespace().nth(1)?.parse::<u64>().ok()? / 1024)
}

struct Grown {
    status: Option<i32>,
    stderr: String,
    report: Value,
    events: Vec<Value>,
    #[cfg(target_os = "linux")]
    peak_mb: u64,
    #[cfg(target_os = "linux")]
    exit_after_hard: Option<Duration>,
}

fn grow(point: &str) -> Grown {
    let temporary = TempDir::new(&format!("symbolic-growth-{point}"));
    let log = temporary.0.join("engine.jsonl");
    let mut child = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env_remove("TALIA_Z3")
        .env("TALIA_TEST_SYMBOLIC_GROWTH", format!("{point}:2048"))
        .args(["check", "--engine", "symbolic", "--length", "1", "--json"])
        .args([
            "--memory-limit",
            &LIMIT_MB.to_string(),
            "--engine-log-counters",
        ])
        .arg("--engine-log")
        .arg(&log)
        .arg("--profile")
        .arg(temporary.0.join("profile.json"))
        .arg(model(&temporary.0, "tiny.tal", TINY))
        .stdout(fs::File::create(temporary.0.join("stdout")).unwrap())
        .stderr(fs::File::create(temporary.0.join("stderr")).unwrap())
        .spawn()
        .unwrap();
    let started = Instant::now();
    #[cfg(target_os = "linux")]
    let mut peak_mb = 0;
    #[cfg(target_os = "linux")]
    let mut over_hard = None;
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        #[cfg(target_os = "linux")]
        {
            let resident = resident_mb(child.id()).unwrap_or(0);
            peak_mb = peak_mb.max(resident);
            if resident > HARD_MB && over_hard.is_none() {
                over_hard = Some(Instant::now());
            }
            if resident > OUTSIDE_CAP_MB {
                child.kill().unwrap();
                child.wait().unwrap();
                panic!(
                    "{point}: the outside cap ended the run at {resident} MB after {:?}",
                    started.elapsed()
                );
            }
        }
        if started.elapsed() > Duration::from_secs(60) {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("{point}: timed out after {:?}", started.elapsed());
        }
        std::thread::sleep(Duration::from_millis(1));
    };
    let stdout = fs::read_to_string(temporary.0.join("stdout")).unwrap();
    Grown {
        status: status.code(),
        stderr: fs::read_to_string(temporary.0.join("stderr")).unwrap(),
        report: serde_json::from_str(&stdout).unwrap_or_else(|error| panic!("{error}: {stdout}")),
        events: fs::read_to_string(log)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect(),
        #[cfg(target_os = "linux")]
        peak_mb,
        #[cfg(target_os = "linux")]
        exit_after_hard: over_hard.map(|at| at.elapsed()),
    }
}

fn event<'a>(grown: &'a Grown, name: &str) -> &'a Value {
    grown
        .events
        .iter()
        .find(|event| event["event"] == name)
        .unwrap_or_else(|| panic!("no {name} event: {:?}", grown.events))
}

#[test]
fn the_hard_stop_ends_a_symbolic_run_that_grows_between_solver_commands() {
    if no_z3("the_hard_stop_ends_a_symbolic_run_that_grows_between_solver_commands") {
        return;
    }
    for (point, in_job) in [
        ("prepare", false),
        ("estimate", true),
        ("before", true),
        ("between", true),
        ("between_jobs", false),
    ] {
        let grown = grow(point);
        let soft = grown
            .events
            .iter()
            .find(|event| event["event"] == "symbolic_memory_stop")
            .cloned()
            .unwrap_or_default();
        let hard = event(&grown, "memory_hard_stop");
        let exit = event(&grown, "exit_check");
        assert_eq!(hard["limit_mb"], LIMIT_MB, "{point}: {hard}");
        assert_eq!(hard["hard_bytes"], HARD_MB * MIB, "{point}: {hard}");
        assert!(
            hard["resident_bytes"]
                .as_u64()
                .is_some_and(|resident| resident > HARD_MB * MIB),
            "{point}: {hard}"
        );
        assert_eq!(exit["last_resort"], true, "{point}: {exit}");
        assert_eq!(exit["leftovers"], 0, "{point}: {exit}");
        let decided_mb = hard["resident_bytes"].as_u64().unwrap() >> 20;
        assert!(
            decided_mb <= DECISION_BOUND_MB,
            "{point}: decided at {decided_mb} MB"
        );
        #[cfg(target_os = "linux")]
        {
            eprintln!(
                "{point}: soft {} ms at {} B, hard {} ms at {} B, exit_check {} ms, peak {} MB, exit {:?} after the hard limit",
                soft["t_ms"],
                soft["resident_bytes"],
                hard["t_ms"],
                hard["resident_bytes"],
                exit["t_ms"],
                grown.peak_mb,
                grown.exit_after_hard
            );
            assert!(
                grown.peak_mb <= PEAK_BOUND_MB,
                "{point}: peak {} MB",
                grown.peak_mb
            );
            match grown.exit_after_hard {
                Some(after) => assert!(
                    after <= EXIT_AFTER_HARD,
                    "{point}: exit {after:?} after the hard limit"
                ),
                None => assert!(
                    grown.peak_mb <= HARD_MB,
                    "{point}: peak {} MB with no time",
                    grown.peak_mb
                ),
            }
        }
        assert_eq!(grown.status, Some(1), "{point}: {}", grown.stderr);
        if in_job {
            assert_eq!(soft["phase"], "between commands", "{point}");
        } else {
            assert!(soft.is_null(), "{point}: {soft}");
        }
        assert!(
            grown.stderr.contains(&format!(
                "the work in progress did not stop before the hard limit of {HARD_MB} MB"
            )),
            "{point}: {}",
            grown.stderr
        );
        let jobs = grown.report["jobs"].as_array().unwrap();
        assert!(!jobs.is_empty(), "{point}: {}", grown.report);
        for job in jobs {
            assert_eq!(job["actual"], "ToolError", "{point}: {job}");
            assert_eq!(job["reason"], "memory limit", "{point}: {job}");
        }
    }
}

#[test]
fn linked_soft_memory_limit_stops_each_job_with_timeout_without_hard_stop() {
    if no_z3("linked_soft_memory_limit_stops_each_job_with_timeout_without_hard_stop") {
        return;
    }
    const SYNTHETIC_RESIDENT_MB: u64 = LIMIT_MB + 1;
    let temporary = TempDir::new("symbolic-soft-limit");
    let log = temporary.0.join("engine.jsonl");
    let started = Instant::now();
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env_remove("TALIA_Z3")
        .env(
            "TALIA_TEST_SYMBOLIC_RESIDENT_MB",
            SYNTHETIC_RESIDENT_MB.to_string(),
        )
        .args(["check", "--engine", "symbolic", "--length", "1", "--json"])
        .args([
            "--memory-limit",
            &LIMIT_MB.to_string(),
            "--engine-log-counters",
        ])
        .arg("--engine-log")
        .arg(&log)
        .arg(model(&temporary.0, "two_jobs.tal", TWO_JOBS))
        .output()
        .unwrap();
    let elapsed = started.elapsed();
    assert!(
        elapsed < Duration::from_secs(15),
        "soft memory stop took {elapsed:?}: {}",
        text(&output)
    );
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    let report: Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", text(&output)));
    let events: Vec<Value> = fs::read_to_string(&log)
        .unwrap()
        .lines()
        .filter(|line| !line.trim().is_empty())
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert!(
        events
            .iter()
            .all(|event| event["event"] != "memory_hard_stop"),
        "expected soft stop at {SYNTHETIC_RESIDENT_MB} MiB under {LIMIT_MB} MiB without hard stop: {events:?}"
    );
    let soft_events: Vec<&Value> = events
        .iter()
        .filter(|event| event["event"] == "symbolic_memory_stop")
        .collect();
    assert_eq!(
        soft_events.len(),
        3,
        "expected one soft stop per job: {events:?}"
    );
    for soft in soft_events {
        assert_eq!(soft["hard_stop_enabled"], true, "{soft}");
        assert_eq!(soft["limit_bytes"], LIMIT_MB * MIB, "{soft}");
        assert_eq!(
            soft["resident_bytes"],
            SYNTHETIC_RESIDENT_MB * MIB,
            "{soft}"
        );
    }
    let started_jobs: Vec<&str> = events
        .iter()
        .filter(|event| event["event"] == "symbolic_job")
        .filter_map(|event| event["property"].as_str())
        .collect();
    assert_eq!(started_jobs, vec!["<structural>", "ok_a", "ok_b"]);
    let jobs = report["jobs"].as_array().unwrap();
    assert_eq!(jobs.len(), 3, "{report}");
    let properties: Vec<&str> = jobs
        .iter()
        .filter_map(|entry| entry["property"].as_str())
        .collect();
    assert_eq!(properties, vec!["<structural>", "ok_a", "ok_b"]);
    for entry in jobs {
        assert_eq!(entry["actual"], "Timeout", "{entry}");
        assert_eq!(entry["matched"], false, "{entry}");
        assert_eq!(
            entry["error"],
            format!("Z3 exceeded its memory limit of {LIMIT_MB} MB"),
            "{entry}"
        );
    }
    let exit = events
        .iter()
        .find(|event| event["event"] == "exit_check")
        .unwrap_or_else(|| panic!("no exit_check event: {events:?}"));
    assert_eq!(exit["leftovers"], 0, "{exit}");
    assert_ne!(exit["last_resort"], true, "{exit}");
}
