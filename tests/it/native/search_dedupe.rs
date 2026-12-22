use std::process::Command;

use serde_json::Value;

fn run(model: &str, workers: usize, disabled: bool, batched: bool) -> (Vec<Value>, String) {
    let log = std::env::temp_dir().join(format!(
        "talia-search-dedupe-{}-{}-{workers}-{disabled}-{batched}-{}.jsonl",
        std::process::id(),
        crate::support::test_name(),
        model.replace('/', "_")
    ));
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command.args([
        "check",
        model,
        "--engine",
        "native",
        "--workers",
        &workers.to_string(),
        "--no-assumption-check",
        "--memory-limit",
        "2048",
        "--json",
        "--disable-opt",
        "seen-disk",
    ]);
    command.arg("--engine-log").arg(&log);
    command.env_remove("TALIA_TEST_PUBLICATION_EDGE_THRESHOLD");
    command.env_remove("TALIA_TEST_EXPANSION_BATCH_SOURCES");
    if !batched {
        command.args(["--disable-opt", "batch-publication"]);
    }
    if disabled {
        command.args(["--disable-opt", "parallel-publish"]);
    }
    let output = command.output().unwrap();
    assert!(
        output.status.success(),
        "{model}: {}\n{}",
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&output.stdout)
    );
    let diagnostics = std::fs::read_to_string(&log).unwrap();
    let _ = std::fs::remove_file(&log);
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    let jobs = report["jobs"].as_array().unwrap().clone();
    assert!(!jobs.is_empty(), "{model}");
    for job in &jobs {
        assert!(job["error"].is_null(), "{model}: {job}");
        assert!(job["incomplete"].is_null(), "{model}: {job}");
    }
    (jobs, diagnostics)
}

#[test]
fn wide_levels_match_across_workers_and_parallel_publish_switch() {
    for (model, states, transitions) in [
        ("tests/fixtures/search-dedupe/ring.tal", 4096, 8192),
        ("tests/fixtures/search-dedupe/layers.tal", 8192, 16384),
    ] {
        let (baseline, _) = run(model, 1, false, false);
        assert!(baseline.iter().any(|job| job["spec"] == "live"));
        for job in &baseline {
            assert_eq!(job["states"], states, "{model}: {job}");
            assert_eq!(job["transitions"], transitions, "{model}: {job}");
        }
        for (workers, disabled) in [(1, true), (4, false), (4, true)] {
            let (jobs, diagnostics) = run(model, workers, disabled, false);
            if workers == 4 && !disabled {
                assert!(
                    diagnostics.lines().any(|line| {
                        let event: Value = serde_json::from_str(line).unwrap();
                        event["event"] == "publication_prepare"
                            && event["candidates"] == 8192
                            && event["workers"] == 4
                    }),
                    "parallel preparation was not reached for {model}: {diagnostics}"
                );
            } else {
                assert!(
                    !diagnostics.contains("\"event\":\"publication_prepare\""),
                    "{diagnostics}"
                );
            }
            assert_eq!(jobs.len(), baseline.len(), "{model}");
            for (actual, expected) in jobs.iter().zip(&baseline) {
                for field in [
                    "scenario",
                    "spec",
                    "property",
                    "actual",
                    "states",
                    "transitions",
                ] {
                    assert_eq!(actual[field], expected[field], "{model}: {field}");
                }
            }
        }
    }
}

#[test]
fn batched_wide_levels_prepare_exact_source_batches() {
    for (model, levels) in [
        ("tests/fixtures/search-dedupe/ring.tal", 1),
        ("tests/fixtures/search-dedupe/layers.tal", 2),
    ] {
        let (whole, _) = run(model, 4, false, false);
        let (batch, log) = run(model, 4, false, true);
        assert_eq!(batch, whole, "{model}");
        let events: Vec<Value> = log
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        for name in ["publication_batch", "publication_prepare"] {
            let events: Vec<_> = events
                .iter()
                .filter(|event| event["event"] == name)
                .collect();
            assert_eq!(events.len(), levels * 4, "{model}: {name}");
            for event in events {
                assert_eq!(event["candidates"], 2048, "{event}");
                if name == "publication_batch" {
                    assert_eq!(
                        event["conditions"],
                        if levels == 1 { 2 } else { 1 },
                        "{event}"
                    );
                } else {
                    assert_eq!(event["workers"], 4, "{event}");
                }
            }
        }
        let pools: Vec<_> = events
            .iter()
            .filter(|event| event["event"] == "publication_pool")
            .collect();
        assert_eq!(pools.len(), 1);
        assert_eq!(pools[0]["workers"], 4);
    }
}
