use serde_json::Value;
use std::process::Command;

const WIDE: &str = "tests/fixtures/seen_disk/u3_wide.tal";
const LIVE: &str = "tests/fixtures/live_cov/cf1s_small.tal";

type Case = (
    &'static str,
    &'static str,
    &'static [&'static str],
    &'static [(&'static str, &'static str)],
    &'static str,
);

const CASES: [Case; 6] = [
    ("plain", WIDE, &[], &[], "3"),
    ("exact", WIDE, &["--exact"], &[], "3"),
    ("deterministic", WIDE, &["--deterministic"], &[], "3"),
    (
        "stop-at-first",
        WIDE,
        &["--stop-at-first", "--exact"],
        &[],
        "3",
    ),
    ("liveness", LIVE, &[], &[], "3"),
    (
        "spill",
        WIDE,
        &["--exact"],
        &[
            ("TALIA_TEST_SPILL_AT_STATES", "500"),
            ("TALIA_TEST_SEEN_AT_STATES", "1000"),
            ("TALIA_TEST_SEEN_EARLY", "0"),
        ],
        "2000",
    ),
];

fn run(
    model: &str,
    workers: &str,
    extra: &[&str],
    settings: &[(&str, &str)],
    source: &str,
    graph_dir: &std::path::Path,
) -> (Option<i32>, Value, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            model,
            "--engine",
            "native",
            "--json",
            "--workers",
            workers,
        ])
        .arg("--graph-dir")
        .arg(graph_dir)
        .args(extra)
        .envs(settings.iter().copied())
        .env("TALIA_TEST_PANIC_AT_SOURCE", source)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    let report = serde_json::from_str(&stdout)
        .unwrap_or_else(|error| panic!("no JSON report ({error}): {stdout}\n{stderr}"));
    (output.status.code(), report, stdout, stderr)
}

#[test]
fn a_worker_panic_ends_the_run_as_an_internal_error_and_no_job_has_a_verdict() {
    let base = std::env::temp_dir().join(format!("talia-panic-net-{}", std::process::id()));
    for (name, model, extra, settings, source) in CASES {
        for workers in ["1", "8"] {
            let label = format!("{name}, {workers} workers");
            let graph_dir = base.join(format!("{name}-{workers}"));
            let (code, report, stdout, stderr) =
                run(model, workers, extra, settings, source, &graph_dir);
            assert_eq!(
                code,
                Some(talia::panic_net::INTERNAL_ERROR_EXIT),
                "{label}: {stderr}"
            );
            let jobs: Vec<&Value> = report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|job| job["reason"] != "not selected")
                .collect();
            assert!(!jobs.is_empty(), "{label}: no jobs: {stdout}");
            for job in jobs {
                assert_eq!(
                    job["actual"], "ToolError",
                    "{label}: a verdict after a panic: {job}"
                );
                assert_eq!(job["matched"], false, "{label}: {job}");
                let error = job["error"].as_str().unwrap_or("");
                assert!(error.starts_with("internal error:"), "{label}: {error}");
                assert!(error.contains("injected worker panic"), "{label}: {error}");
                assert!(
                    error.contains("worker_levels.rs:"),
                    "{label}: no file and line: {error}"
                );
                assert!(
                    job["trace"].is_null(),
                    "{label}: a trace after a panic: {job}"
                );
                assert!(
                    job["states"].is_null() && job["transitions"].is_null(),
                    "{label}: a count after a panic: {job}"
                );
            }
            assert!(
                report["graph"].is_null() && report["graph_dir"].is_null(),
                "{label}: a graph after a panic"
            );
            let written = std::fs::read_dir(&graph_dir).map_or(0, Iterator::count);
            assert_eq!(written, 0, "{label}: a graph folder was written");
            for text in [&stdout, &stderr] {
                assert!(
                    !text.contains("PoisonError") && !text.contains("poisoned"),
                    "{label}: {text}"
                );
            }
            assert_eq!(
                stderr.matches("panicked at").count(),
                1,
                "{label}: more than the first panic was printed:\n{stderr}"
            );
        }
    }
    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn a_panicked_disk_chunk_never_reaches_collection() {
    let base = std::env::temp_dir().join(format!("talia-panic-chunk-{}", std::process::id()));
    std::fs::create_dir_all(&base).unwrap();
    for (name, workers, fresh) in [
        ("pool", "2", false),
        ("fresh", "2", true),
        ("inline", "1", false),
    ] {
        let log = base.join(format!("{name}.jsonl"));
        let graph = base.join(name);
        let mut args = vec!["--exact", "--engine-log", log.to_str().unwrap()];
        if fresh {
            args.extend(["--disable-opt", "worker-pool"]);
        }
        let (code, report, stdout, stderr) = run(
            "tests/fixtures/level_disk/chunk.tal",
            workers,
            &args,
            &[
                ("TALIA_TEST_SPILL_AT_STATES", "1"),
                ("TALIA_TEST_SEEN_AT_STATES", "1"),
                ("TALIA_TEST_SEEN_EARLY", "0"),
                ("TALIA_TEST_VALUE_GC_EVERY_LEVEL", "1"),
            ],
            "2",
            &graph,
        );
        assert_eq!(
            code,
            Some(talia::panic_net::INTERNAL_ERROR_EXIT),
            "{name}: {stderr}"
        );
        assert_eq!(stderr.matches("panicked at").count(), 1, "{name}: {stderr}");
        assert!(!stderr.contains("PoisonError"), "{name}: {stderr}");
        assert!(
            report["graph"].is_null() && report["graph_dir"].is_null(),
            "{name}: {stdout}"
        );
        assert_eq!(std::fs::read_dir(graph).map_or(0, Iterator::count), 0);
        let jobs = report["jobs"].as_array().unwrap();
        assert_eq!(jobs.len(), 2, "{name}: {stdout}");
        for job in jobs {
            assert_eq!(job["actual"], "ToolError", "{name}: {job}");
            assert!(
                job["trace"].is_null() && job["states"].is_null(),
                "{name}: {job}"
            );
            let error = job["error"].as_str().unwrap();
            assert!(
                error.contains("injected worker panic") && error.contains("worker_levels.rs:"),
                "{name}: {error}"
            );
        }
        let events: Vec<Value> = std::fs::read_to_string(log)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        let start = events
            .iter()
            .position(|event| event["event"] == "level_work_budget")
            .expect("the first level ran on disk");
        assert_eq!(events[start]["level"], 0);
        assert!(events[start]["positions"].as_u64().unwrap() >= 48);
        let collected = |event: &Value| event["event"] == "arena_collection";
        assert!(
            events[..start].iter().any(collected),
            "{name}: GC was disabled"
        );
        assert!(
            !events[start..].iter().any(collected),
            "{name}: collected the failed chunk"
        );
    }
    std::fs::remove_dir_all(base).unwrap();
}

#[test]
fn the_exit_code_table_names_the_internal_error_codes() {
    let text = std::fs::read_to_string(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/docs/reference/cli.md"
    ))
    .unwrap();
    for (code, words) in [
        (
            talia::panic_net::INTERNAL_ERROR_EXIT,
            "a bug in Talia, not in the model",
        ),
        (
            talia::panic_net::UNCAUGHT_PANIC_EXIT,
            "could not write its report",
        ),
    ] {
        let row = text
            .lines()
            .find(|line| line.starts_with(&format!("| `{code}` |")))
            .unwrap_or_else(|| panic!("no row for exit code {code} in cli.md"));
        assert!(row.contains(words), "{row}");
    }
}
