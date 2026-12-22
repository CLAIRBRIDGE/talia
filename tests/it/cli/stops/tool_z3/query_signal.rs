use super::*;
use std::fmt::Write as _;

fn nonlinear_model() -> String {
    const VARIABLES: usize = 300;
    let mut source = String::new();
    for i in 0..VARIABLES {
        writeln!(source, "state x{i}: Int").unwrap();
    }
    source.push_str("init {\n");
    for i in 0..VARIABLES {
        writeln!(source, "  x{i} = {}", (i % 7) + 2).unwrap();
    }
    source.push_str("}\naction mix {\n  next {\n");
    for i in 0..VARIABLES {
        writeln!(
            source,
            "    x{i}' = x{i} * x{} + x{}",
            (i + 1) % VARIABLES,
            (i + 7) % VARIABLES
        )
        .unwrap();
    }
    source.push_str("  }\n}\nstep { mix }\ninvariant never_small { x0 != 987654321 }\ntemporal z_after { always { x0 == x0 } }\nspec main { allow Deadlock }\n");
    source
}

fn interrupted_query(
    source: &Path,
    directory: &Path,
    fallback: Option<&std::ffi::OsStr>,
    signal: libc::c_int,
    name: &str,
) -> Value {
    let log = directory.join("query.jsonl");
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command.env_remove("TALIA_Z3");
    if let Some(fallback) = fallback {
        command.env("TALIA_Z3", fallback);
    }
    let mut child = command
        .args([
            "check",
            "--engine",
            "symbolic",
            "--length",
            "2",
            "--timeout",
            "2",
            "--memory-limit",
            "8192",
            "--json",
            "--engine-log-counters",
        ])
        .arg("--engine-log")
        .arg(&log)
        .arg("--profile")
        .arg(directory.join("profile.json"))
        .arg(source)
        .stdout(fs::File::create(directory.join("stdout")).unwrap())
        .stderr(fs::File::create(directory.join("stderr")).unwrap())
        .spawn()
        .unwrap();
    let started = Instant::now();
    let counts = || {
        let mut begins = 0usize;
        let mut ends = 0usize;
        for line in fs::read_to_string(&log).unwrap_or_default().lines() {
            let Ok(event) = serde_json::from_str::<Value>(line) else {
                continue;
            };
            match event["event"].as_str() {
                Some("z3_query_begin") => begins += 1,
                Some("z3_query") => ends += 1,
                _ => {}
            }
        }
        (begins, ends)
    };
    let (begins, ends) = loop {
        let pair = counts();
        if pair.0 >= 5 {
            break pair;
        }
        if child.try_wait().unwrap().is_some() || started.elapsed() > Duration::from_secs(15) {
            let _ = child.kill();
            let _ = child.wait();
            panic!(
                "the fifth Z3 query did not start: {}",
                fs::read_to_string(&log).unwrap_or_default()
            );
        }
        thread::sleep(Duration::from_millis(1));
    };
    assert_eq!(begins, 5, "the fifth query must be active before signaling");
    assert_eq!(ends, 4, "the fifth query must still be running");
    // SAFETY: `child` is the Talia process spawned above and has not been reaped.
    assert_eq!(unsafe { libc::kill(child.id() as libc::pid_t, signal) }, 0);
    let (output, _) = finish(directory, child, Duration::from_secs(15));
    assert_eq!(output.status.code(), Some(130), "{}", text(&output));
    assert_eq!(counts().0, 5, "later jobs must not start a query");
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    let jobs = report["jobs"].as_array().unwrap();
    assert_eq!(jobs.len(), 3, "{report}");
    assert_eq!(jobs[0]["actual"], "ToolError", "{report}");
    assert_eq!(
        jobs[0]["error"],
        format!("Z3 check interrupted by {name}"),
        "{report}"
    );
    assert_eq!(jobs[0]["reason"], "interrupted", "{report}");
    for job in &jobs[1..] {
        assert_eq!(job["actual"], "NotChecked", "{report}");
        assert_eq!(job["reason"], "interrupted", "{report}");
    }
    report
}

#[test]
fn linked_queries_leave_sigint_and_sigterm_to_talia() {
    let model_dir = TempDir::new("query-signal-model");
    let source = model(&model_dir.0, "products.tal", &nonlinear_model());
    let fallback = std::env::var_os("TALIA_TEST_Z3_FALLBACK");
    for (signal, name) in [(libc::SIGINT, "Ctrl-C"), (libc::SIGTERM, "SIGTERM")] {
        let linked = TempDir::new("query-signal-linked");
        let linked_report = interrupted_query(&source, &linked.0, None, signal, name);
        if let Some(fallback) = &fallback {
            let child = TempDir::new("query-signal-child");
            assert_eq!(
                linked_report,
                interrupted_query(&source, &child.0, Some(fallback), signal, name)
            );
        }
    }
}
