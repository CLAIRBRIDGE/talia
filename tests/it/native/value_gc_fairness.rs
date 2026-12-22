use serde_json::Value;
use std::process::Command;

fn run(model: &str, every_level: bool) -> (Option<i32>, Value) {
    run_on(model, every_level, &[], &[])
}

fn run_on(
    model: &str,
    every_level: bool,
    envs: &[(&str, &str)],
    extra: &[&str],
) -> (Option<i32>, Value) {
    run_with_nofile(model, every_level, envs, extra, None)
}

fn run_with_nofile(
    model: &str,
    every_level: bool,
    envs: &[(&str, &str)],
    extra: &[&str],
    nofile_limit: Option<u64>,
) -> (Option<i32>, Value) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command.envs(envs.iter().copied());
    command.args([
        "check",
        model,
        "--engine",
        "native",
        "--json",
        "--timeout",
        "80",
    ]);
    command.args(extra);
    command.env_remove("TALIA_TEST_VALUE_GC_EVERY_LEVEL");
    if every_level {
        command.env("TALIA_TEST_VALUE_GC_EVERY_LEVEL", "1");
    }
    #[cfg(unix)]
    if let Some(limit) = nofile_limit {
        use std::os::unix::process::CommandExt;
        unsafe {
            command.pre_exec(move || {
                let mut now = libc::rlimit {
                    rlim_cur: 0,
                    rlim_max: 0,
                };
                if libc::getrlimit(libc::RLIMIT_NOFILE, &mut now) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                let cap = limit as libc::rlim_t;
                let set = libc::rlimit {
                    rlim_cur: now.rlim_cur.min(cap),
                    rlim_max: now.rlim_max.min(cap),
                };
                if libc::setrlimit(libc::RLIMIT_NOFILE, &set) != 0 {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
    }
    #[cfg(not(unix))]
    let _ = nofile_limit;
    let output = command.output().unwrap();
    let report = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{model}: {error}: {}",
            String::from_utf8_lossy(&output.stderr)
        )
    });
    (output.status.code(), report)
}

fn verdicts(report: &Value) -> Vec<(String, String, u64)> {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| {
            (
                job["property"].as_str().unwrap_or_default().to_string(),
                job["actual"].as_str().unwrap_or_default().to_string(),
                job["states"].as_u64().unwrap_or(0),
            )
        })
        .collect()
}

#[test]
fn a_collection_at_every_level_changes_no_verdict_of_a_model_with_composite_fair_arguments() {
    for model in [
        "examples/public/ports/allocator/allocator_refinement.tal",
        "examples/public/ports/allocator/mc_scheduling_allocator.tal",
    ] {
        let (code, default) = run(model, false);
        let (every_code, every) = run(model, true);
        assert_eq!(code, every_code, "{model}");
        assert_eq!(verdicts(&default), verdicts(&every), "{model}");
        assert!(!verdicts(&default).is_empty(), "{model}");
    }
}

#[test]
fn a_computed_fair_argument_survives_a_collection_at_every_level() {
    let model = "tests/fixtures/value_gc/fair_computed_argument.tal";
    let (code, default) = run_with_nofile(model, false, &[], &[], Some(128));
    let (every_code, every) = run(model, true);
    assert_eq!(code, Some(0), "{default}");
    assert_eq!(every_code, Some(0), "{every}");
    let rows = verdicts(&every);
    assert!(!rows.is_empty(), "{every}");
    assert_eq!(verdicts(&default), rows);
    assert!(
        rows.iter()
            .all(|(_, actual, states)| actual == "Holds" && *states == 150_001),
        "{every}"
    );
}

#[test]
fn a_view_search_with_a_computed_fair_argument_survives_a_collection_at_every_level() {
    let model = "tests/fixtures/value_gc/view_fair_computed_argument.tal";
    let (_, default) = run(model, false);
    let (_, every) = run(model, true);
    assert_eq!(verdicts(&default), verdicts(&every));
    assert!(
        verdicts(&every)
            .iter()
            .all(|(_, actual, states)| actual == "Holds" && *states == 41),
        "{every}"
    );
}

#[test]
fn a_never_taken_fair_action_keeps_its_computed_argument_on_every_route() {
    let model = "tests/fixtures/value_gc/fair_never_taken.tal";
    let disk = [
        ("TALIA_TEST_SPILL_AT_STATES", "1"),
        ("TALIA_TEST_LEVEL_CHUNK", "1000"),
    ];
    let moved = [
        ("TALIA_TEST_SPILL_AT_STATES", "1"),
        ("TALIA_TEST_LEVEL_CHUNK", "1000"),
        ("TALIA_TEST_SEEN_AT_STATES", "2"),
    ];
    let routes: [(&str, &[(&str, &str)], &[&str]); 3] = [
        ("ram", &[], &[]),
        ("disk", &disk, &[]),
        ("move", &moved, &["--recent-states", "50"]),
    ];
    for (name, envs, extra) in routes {
        let (code, every) = run_on(model, true, envs, extra);
        assert_eq!(code, Some(0), "{name}: {every}");
        assert!(
            verdicts(&every)
                .iter()
                .all(|(_, actual, states)| actual == "Holds" && *states == 3_001),
            "{name}: {every}"
        );
    }
}
