use serde_json::Value;
use std::process::Command;

const MODELS: [&str; 2] = [
    "tests/fixtures/report-graph/move.tal",
    "tests/fixtures/report-graph/move_constraint.tal",
];
const MODES: [&[&str]; 2] = [&["--deterministic"], &["--deterministic", "--exact"]];
const FORCED: [(&str, &str); 2] = [
    ("TALIA_TEST_SPILL_AT_STATES", "60"),
    ("TALIA_TEST_SEEN_AT_STATES", "60"),
];
const EARLY: [(&str, &str); 2] = [
    ("TALIA_TEST_SPILL_AT_STATES", "1"),
    ("TALIA_TEST_SEEN_AT_STATES", "1"),
];

fn modes() -> Vec<&'static [&'static str]> {
    let exact_only = std::env::var("TALIA_TEST_GRAPH_MODES").is_ok_and(|v| v == "exact");
    MODES
        .into_iter()
        .filter(|mode| !exact_only || mode.contains(&"--exact"))
        .collect()
}

struct Run {
    report: Value,
    graph_text: String,
    events: Vec<Value>,
}

fn run(model: &str, workers: &str, settings: &[(&str, &str)], extra: &[&str]) -> Run {
    static RUN: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let log = std::env::temp_dir().join(format!(
        "talia-report-graph-move-{}-{}.jsonl",
        std::process::id(),
        RUN.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    let _ = std::fs::remove_file(&log);
    let cache =
        std::env::temp_dir().join(format!("talia-report-graph-move-{}", std::process::id()));
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args(["check", model, "--graph", "--json", "--timeout", "120"])
        .args(["--engine", "native", "--no-assumption-check"])
        .args(["--workers", workers, "--memory-limit", "2048"])
        .args([
            "--engine-log",
            log.to_str().unwrap(),
            "--engine-log-counters",
        ])
        .args(extra)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("XDG_CACHE_HOME", cache)
        .env_remove("TALIA_TEST_SPILL_AT_STATES")
        .env_remove("TALIA_TEST_SEEN_AT_STATES")
        .envs(settings.iter().copied());
    let output = command.output().unwrap();
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    let report: Value = serde_json::from_str(&text).unwrap_or_else(|error| {
        panic!(
            "{error}: {text}\n{}",
            String::from_utf8_lossy(&output.stderr)
        )
    });
    assert!(report.get("graph_omitted").is_none(), "{report}");
    let graph = report.get("graph").expect("a graph field");
    assert!(graph.is_object(), "{graph}");
    let events = std::fs::read_to_string(&log)
        .unwrap_or_default()
        .lines()
        .filter_map(|line| serde_json::from_str(line).ok())
        .collect();
    Run {
        graph_text: serde_json::to_string(graph).unwrap(),
        report,
        events,
    }
}

fn results(report: &Value) -> Vec<Value> {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| {
            let mut job = job.clone();
            for key in ["elapsed_ms", "time_ms", "incomplete"] {
                job.as_object_mut().unwrap().remove(key);
            }
            job
        })
        .collect()
}

fn ram_run(model: &str, workers: &str, mode: &[&str]) -> Run {
    run(model, workers, &[], mode)
}

fn moved(events: &[Value]) -> bool {
    events.iter().any(|event| event["event"] == "seen_move")
}

#[test]
fn the_graph_bytes_do_not_change_with_a_forced_seen_move() {
    for model in MODELS {
        for mode in modes() {
            for workers in ["1", "4"] {
                let name = format!("{model} {mode:?} workers {workers}");
                let ram = ram_run(model, workers, mode);
                let forced = run(model, workers, &FORCED, mode);
                assert!(!moved(&ram.events), "{name}");
                assert_eq!(forced.graph_text, ram.graph_text, "{name}");
                assert_eq!(results(&forced.report), results(&ram.report), "{name}");
                assert!(!ram.report["graph"]["edges"].as_array().unwrap().is_empty());
            }
        }
    }
    let grid = ram_run(MODELS[0], "1", &[]);
    assert_eq!(
        grid.report["graph"]["states"].as_array().unwrap().len(),
        169
    );
}

#[test]
fn an_early_move_gives_the_ram_graph_at_every_worker_count() {
    for model in MODELS {
        for mode in modes() {
            let ram = ram_run(model, "1", mode);
            for workers in ["1", "2", "4", "8"] {
                let early = run(model, workers, &EARLY, mode);
                assert_eq!(
                    early.graph_text, ram.graph_text,
                    "{model} {mode:?} workers {workers}"
                );
            }
        }
    }
}

#[test]
fn the_graph_bytes_do_not_depend_on_the_worker_count() {
    for model in MODELS {
        for mode in modes() {
            let one = run(model, "1", &FORCED, mode);
            for workers in ["2", "4", "8"] {
                assert_eq!(
                    run(model, workers, &FORCED, mode).graph_text,
                    one.graph_text,
                    "{model} {mode:?} workers {workers}"
                );
            }
        }
    }
}

#[test]
fn the_forced_move_happens_with_a_graph() {
    for model in MODELS {
        for mode in modes() {
            for workers in ["1", "4"] {
                let forced = run(model, workers, &FORCED, mode);
                assert!(
                    moved(&forced.events),
                    "no seen_move event: {model} {mode:?} workers {workers}"
                );
            }
        }
    }
}

fn by_value(graph: &Value) -> (Vec<String>, Vec<(String, String, String)>) {
    let values = graph["values"].as_array().unwrap();
    let states: Vec<String> = graph["states"]
        .as_array()
        .unwrap()
        .iter()
        .map(|state| {
            state
                .as_array()
                .unwrap()
                .iter()
                .enumerate()
                .map(|(variable, at)| values[variable][at.as_u64().unwrap() as usize].to_string())
                .collect::<Vec<_>>()
                .join(",")
        })
        .collect();
    let actions: Vec<&str> = graph["actions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|a| a["action"].as_str().unwrap())
        .collect();
    let mut edges: Vec<_> = graph["edges"]
        .as_array()
        .unwrap()
        .chunks(3)
        .map(|e| {
            (
                states[e[0].as_u64().unwrap() as usize].clone(),
                states[e[1].as_u64().unwrap() as usize].clone(),
                actions[e[2].as_u64().unwrap() as usize].to_string(),
            )
        })
        .collect();
    edges.sort();
    let mut sorted = states;
    sorted.sort();
    (sorted, edges)
}

#[test]
fn a_plain_graph_equals_the_deterministic_graph_by_value() {
    for model in MODELS {
        for exact in [&[][..], &["--exact"][..]] {
            let mut det = vec!["--deterministic"];
            det.extend_from_slice(exact);
            let want = by_value(&run(model, "1", &[], &det).report["graph"]);
            for workers in ["1", "4", "8"] {
                for settings in [&[][..], &FORCED[..]] {
                    let plain = run(model, workers, settings, exact);
                    assert_eq!(
                        by_value(&plain.report["graph"]),
                        want,
                        "{model} {exact:?} workers {workers} {settings:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn repeated_edges_keep_distinct_actions_across_a_deterministic_move() {
    let model = "tests/fixtures/report-graph/duplicate_edges.tal";
    for mode in modes() {
        let ram = ram_run(model, "1", mode);
        let forced = run(model, "4", &FORCED, mode);
        assert!(!moved(&ram.events) && moved(&forced.events), "{mode:?}");
        assert_eq!(forced.graph_text, ram.graph_text, "{mode:?}");
        assert_eq!(results(&forced.report), results(&ram.report), "{mode:?}");
        assert_eq!(ram.report["jobs"][0]["actual"], "Holds");
        let (states, edges) = by_value(&ram.report["graph"]);
        assert_eq!(states.len(), 169);
        assert_eq!(edges.len(), 3 * 12 * 13);
        assert!(edges.windows(2).all(|pair| pair[0] != pair[1]));
        for action in ["a_up", "also_a_up", "b_up"] {
            assert_eq!(edges.iter().filter(|e| e.2 == action).count(), 12 * 13);
        }
    }
}
