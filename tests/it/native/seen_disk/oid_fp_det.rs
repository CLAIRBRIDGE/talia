use serde_json::Value;
use std::path::PathBuf;
use std::process::Command;

const SORTED: [&str; 2] = ["--disable-opt", "deterministic-at-once"];
const STAGGER: (&str, &str) = ("TALIA_TEST_CLAIM_STAGGER_US", "200");
const MOVE: [(&str, &str); 2] = [
    ("TALIA_TEST_SPILL_AT_STATES", "60"),
    ("TALIA_TEST_SEEN_AT_STATES", "20"),
];
const GRID: &str = "tests/fixtures/report-graph/move.tal";
const WIDE: &str = "tests/fixtures/live_cov/cf1s_small.tal";
const BRANCH: &str = "tests/fixtures/stop-verdict/m09_branch.tal";

struct Run {
    report: Value,
    dir: Option<PathBuf>,
}

fn run(model: &str, extra: &[&str], settings: &[(&str, &str)], graph_dir: Option<&str>) -> Run {
    run_with_limit(model, extra, settings, graph_dir, Some("2048"))
}

fn run_with_limit(
    model: &str,
    extra: &[&str],
    settings: &[(&str, &str)],
    graph_dir: Option<&str>,
    limit: Option<&str>,
) -> Run {
    static RUN: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let dir = graph_dir.map(|name| {
        let dir = std::env::temp_dir().join(format!(
            "talia-oid-fp-det-{}-{name}-{}",
            std::process::id(),
            RUN.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
        ));
        let _ = std::fs::remove_dir_all(&dir);
        dir
    });
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args([
            "check",
            model,
            "--json",
            "--engine",
            "native",
            "--no-assumption-check",
            "--fingerprint",
        ])
        .args(["--timeout", "120"])
        .args(extra)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env_remove("TALIA_TEST_SPILL_AT_STATES")
        .env_remove("TALIA_TEST_SEEN_AT_STATES")
        .env_remove("TALIA_TEST_CLAIM_STAGGER_US")
        .envs(settings.iter().copied());
    if let Some(limit) = limit {
        command.args(["--memory-limit", limit]);
    }
    if let Some(dir) = &dir {
        command.args(["--graph", "--graph-dir", dir.to_str().unwrap()]);
    }
    let output = command.output().unwrap();
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    let report: Value = serde_json::from_str(&text).unwrap_or_else(|error| {
        panic!(
            "{error}: {text}\n{}",
            String::from_utf8_lossy(&output.stderr)
        )
    });
    Run { report, dir }
}

fn jobs(run: &Run) -> Value {
    fn clean(value: &Value) -> Value {
        match value {
            Value::Object(map) => Value::Object(
                map.iter()
                    .filter(|(key, _)| {
                        !matches!(
                            key.as_str(),
                            "elapsed_ms" | "time_ms" | "ms" | "duration_ms"
                        )
                    })
                    .map(|(key, value)| (key.clone(), clean(value)))
                    .collect(),
            ),
            Value::Array(items) => Value::Array(items.iter().map(clean).collect()),
            other => other.clone(),
        }
    }
    clean(&run.report["jobs"])
}

fn choice(run: &Run, setting: &str) -> String {
    run.report["optimize"]
        .as_array()
        .and_then(|all| all.iter().find(|c| c["setting"] == setting))
        .map(|c| c["choice"].as_str().unwrap().to_string())
        .unwrap_or_default()
}

fn files(run: &Run) -> (Vec<u8>, Vec<u8>) {
    let dir = run.dir.as_ref().unwrap();
    (
        std::fs::read(dir.join("steps.parquet"))
            .unwrap_or_else(|e| panic!("{e}: {:#}", run.report["graph_omitted"])),
        std::fs::read(dir.join("states.parquet")).unwrap(),
    )
}

#[test]
fn the_graph_folder_of_a_fingerprint_discovery_run_equals_the_sorted_protocol() {
    for flag in ["--deterministic", "--tlc-parity"] {
        let mut sorted_args = vec![flag];
        sorted_args.extend(SORTED);
        let sorted = run(GRID, &sorted_args, &[], Some("sorted"));
        assert_eq!(choice(&sorted, "edge targets"), "sorted", "{flag}");
        let want = files(&sorted);
        for (settings, name) in [
            (vec![], "memory"),
            (vec![STAGGER], "stagger"),
            (MOVE.to_vec(), "move"),
        ] {
            for workers in ["1", "2", "4", "8"] {
                for round in 0..2 {
                    let new = run(GRID, &[flag, "--workers", workers], &settings, Some("new"));
                    assert_eq!(
                        choice(&new, "edge targets"),
                        "at once",
                        "{flag} {name} w{workers}"
                    );
                    assert_eq!(
                        files(&new),
                        want,
                        "{flag} {name} workers {workers} round {round}"
                    );
                    assert_eq!(jobs(&new), jobs(&sorted), "{flag} {name} workers {workers}");
                }
            }
        }
    }
}

#[test]
fn a_plain_fingerprint_discovery_run_gives_the_report_of_the_sorted_protocol() {
    for flag in ["--deterministic", "--tlc-parity"] {
        for property in ["inv", "alw", "alw2"] {
            let mut sorted_args = vec![flag, "--property", property];
            sorted_args.extend(SORTED);
            let sorted = run(BRANCH, &sorted_args, &[], None);
            for workers in ["1", "2", "4", "8"] {
                let new = run(
                    BRANCH,
                    &[flag, "--property", property, "--workers", workers],
                    &[STAGGER],
                    None,
                );
                if property == "inv" {
                    assert_eq!(
                        choice(&new, "deterministic numbering"),
                        "at join",
                        "{flag} {property} w{workers}"
                    );
                }
                assert_eq!(
                    jobs(&new),
                    jobs(&sorted),
                    "{flag} {property} workers {workers}"
                );
            }
        }
    }
}

#[test]
fn a_wide_fingerprint_graph_run_equals_the_sorted_protocol_at_eight_workers() {
    let args = ["--deterministic", "--property", "type_ok"];
    let mut sorted_args = args.to_vec();
    sorted_args.extend(SORTED);
    let sorted = run(WIDE, &sorted_args, &[], Some("wide-sorted"));
    let want = files(&sorted);
    for round in 0..3 {
        let mut new_args = args.to_vec();
        new_args.extend(["--workers", "8"]);
        let new = run(WIDE, &new_args, &[], Some("wide-new"));
        assert_eq!(choice(&new, "edge targets"), "at once");
        assert_eq!(files(&new), want, "round {round}");
        assert_eq!(jobs(&new), jobs(&sorted), "round {round}");
    }
}

#[test]
fn a_liveness_model_in_fingerprint_mode_through_the_library_keeps_its_verdicts() {
    use talia::{backend, check, explore, parser, trace::Actual};
    for file in [
        "tests/compiler/fixtures/valid/expectation-precedence.tal",
        "tests/fixtures/stop-verdict/m09_branch.tal",
    ] {
        let source = std::fs::read_to_string(file).unwrap();
        let checked = check::check(parser::parse(file, &source).unwrap()).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        let run = |workers: usize, fingerprint: bool, tlc_parity: bool| {
            explore::check_with_options(
                &compilation.source,
                &checked,
                &compilation.artifacts.jobs,
                &explore::Options {
                    workers,
                    deterministic: !tlc_parity,
                    tlc_parity,
                    fingerprint,
                    ..Default::default()
                },
                true,
            )
        };
        let outcomes =
            |report: &talia::trace::Report| -> Vec<(String, String, Actual, Option<u64>)> {
                report
                    .jobs
                    .iter()
                    .map(|job| {
                        (
                            job.property.clone(),
                            job.scenario.clone(),
                            job.actual.clone(),
                            job.states,
                        )
                    })
                    .collect()
            };
        for tlc_parity in [false, true] {
            let exact = run(1, false, tlc_parity);
            assert!(
                exact.jobs.iter().all(|job| job.actual != Actual::ToolError),
                "{file}: {:?}",
                exact.jobs.iter().map(|j| &j.error).collect::<Vec<_>>()
            );
            let one = run(1, true, tlc_parity);
            for job in &one.jobs {
                assert!(
                    job.actual != Actual::ToolError,
                    "{file} tlc_parity {tlc_parity}: {} {:?}",
                    job.property,
                    job.error
                );
            }
            assert_eq!(
                outcomes(&one),
                outcomes(&exact),
                "{file} tlc_parity {tlc_parity}"
            );
            for workers in [4, 8] {
                let many = run(workers, true, tlc_parity);
                assert_eq!(
                    outcomes(&many),
                    outcomes(&one),
                    "{file} tlc_parity {tlc_parity} workers {workers}"
                );
                for (left, right) in one.jobs.iter().zip(&many.jobs) {
                    assert_eq!(
                        left.trace, right.trace,
                        "{file} {} workers {workers}",
                        left.property
                    );
                    assert_eq!(
                        left.transitions, right.transitions,
                        "{file} {}",
                        left.property
                    );
                }
            }
        }
    }
}

#[test]
fn a_fingerprint_discovery_run_that_moves_its_seen_set_early_keeps_running_and_its_answers() {
    const EARLY_MOVE: [(&str, &str); 3] = [
        ("TALIA_TEST_SPILL_AT_STATES", "3000"),
        ("TALIA_TEST_SEEN_AT_STATES", "1000"),
        ("TALIA_TEST_SEEN_EARLY", "500"),
    ];
    const EARLY_GRID: [(&str, &str); 3] = [
        ("TALIA_TEST_SPILL_AT_STATES", "60"),
        ("TALIA_TEST_SEEN_AT_STATES", "20"),
        ("TALIA_TEST_SEEN_EARLY", "10"),
    ];
    for flag in ["--deterministic", "--tlc-parity"] {
        let mut sorted_args = vec![flag, "--property", "type_ok"];
        sorted_args.extend(SORTED);
        let sorted = run(WIDE, &sorted_args, &[], None);
        let mut sorted_graph_args = vec![flag];
        sorted_graph_args.extend(SORTED);
        let sorted_graph = run(GRID, &sorted_graph_args, &[], Some("early-sweep-sorted"));
        for workers in ["1", "4"] {
            let new = run_with_limit(
                WIDE,
                &[flag, "--property", "type_ok", "--workers", workers],
                &EARLY_MOVE,
                None,
                None,
            );
            assert_eq!(jobs(&new), jobs(&sorted), "{flag} workers {workers}");
            let graph = run_with_limit(
                GRID,
                &[flag, "--workers", workers],
                &EARLY_GRID,
                Some("early-sweep"),
                None,
            );
            assert_eq!(
                files(&graph),
                files(&sorted_graph),
                "{flag} workers {workers}: the graph folder after an early sweep"
            );
        }
    }
}
