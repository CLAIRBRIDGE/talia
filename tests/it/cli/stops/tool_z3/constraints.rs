use super::*;

fn check_constraints(
    extra: &[&str],
    fallback: Option<&std::ffi::OsStr>,
    watch_limit: Option<&str>,
) -> (Option<i32>, Value, Vec<Value>) {
    let temporary = TempDir::new("symbolic-constraints");
    let log = temporary.0.join("engine.jsonl");
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command.env_remove("TALIA_Z3");
    if let Some(fallback) = fallback {
        command.env("TALIA_Z3", fallback);
    }
    if let Some(watch_limit) = watch_limit {
        command.env("TALIA_TEST_MEMORY_WATCH_LIMIT_MB", watch_limit);
    }
    let output = command
        .args([
            "check",
            "--engine",
            "symbolic",
            "--length",
            "4",
            "--instance-constraints",
            "--json",
            "--engine-log-counters",
        ])
        .arg("--engine-log")
        .arg(&log)
        .arg("--profile")
        .arg(temporary.0.join("profile.json"))
        .args(extra)
        .arg(
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("tests/fixtures/stops/constraint_watch/main.tal"),
        )
        .output()
        .unwrap();
    let report = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", text(&output)));
    let events = fs::read_to_string(log)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    (output.status.code(), report, events)
}

#[test]
fn instance_constraints_use_the_whole_run_deadline() {
    let fallback = std::env::var_os("TALIA_TEST_Z3_FALLBACK");
    for solver in std::iter::once(None).chain(fallback.as_deref().map(Some)) {
        let (status, report, events) = check_constraints(&["--max-millis", "1"], solver, None);
        assert_eq!(status, Some(1), "{report}");
        assert_eq!(report["jobs"][0]["actual"], "Timeout", "{report}");
        assert!(
            events
                .iter()
                .all(|event| event["property"] != "a__main__talia_watch_constraint"),
            "{events:?}"
        );
    }
    let Some(fallback) = fallback else { return };
    let temporary = TempDir::new("constraint-deadline-child");
    let wrapper = temporary.0.join("z3");
    std::os::unix::fs::symlink(fallback, temporary.0.join("real-z3")).unwrap();
    write_executable(
        &wrapper,
        "#!/bin/sh\nhere=${0%/*}\nif mkdir \"$here/structural\" 2>/dev/null || mkdir \"$here/invariant\" 2>/dev/null; then\n  exec \"$here/real-z3\" \"$@\"\nfi\nexec sleep 5\n",
    );
    let (_, report, events) = check_constraints(
        &["--max-millis", "2000", "--timeout", "10"],
        Some(wrapper.as_os_str()),
        None,
    );
    let jobs = report["jobs"].as_array().unwrap();
    assert_eq!(jobs.len(), 2, "{report}");
    assert_eq!(jobs[0]["actual"], "BoundedHolds", "{report}");
    assert_eq!(jobs[1]["actual"], "Counterexample", "{report}");
    assert!(
        events.iter().any(|event| event["event"] == "symbolic_job"
            && event["property"] == "a__main__talia_watch_constraint"),
        "{events:?}"
    );
    assert!(
        report["warnings"]
            .to_string()
            .contains("the check reached --max-millis"),
        "{report}"
    );
}

#[test]
fn linked_instance_constraints_arm_the_cli_hard_memory_stop() {
    let (status, report, events) = check_constraints(&["--memory-limit", "64"], None, Some("1"));
    assert_eq!(status, Some(1), "{report}");
    let start = events
        .iter()
        .position(|event| {
            event["event"] == "symbolic_job"
                && event["property"] == "a__main__talia_watch_constraint"
        })
        .unwrap();
    let mut job_events = events[start + 1..]
        .iter()
        .take_while(|event| event["event"] != "symbolic_job_end");
    assert!(
        job_events
            .any(|event| event["event"] == "symbolic_memory_stop"
                && event["hard_stop_enabled"] == true),
        "{events:?}"
    );
    assert!(
        report["warnings"]
            .to_string()
            .contains("Z3 exceeded its memory limit of 1 MB"),
        "{report}"
    );
}
