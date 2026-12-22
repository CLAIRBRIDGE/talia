use serde_json::Value;
use std::process::Command;

const MODELS: [&str; 2] = [
    "tests/fixtures/report-graph/move.tal",
    "tests/fixtures/report-graph/move_constraint.tal",
];
const MODES: [&[&str]; 2] = [&[], &["--exact"]];
const MOVE: [(&str, &str); 2] = [
    ("TALIA_TEST_SPILL_AT_STATES", "60"),
    ("TALIA_TEST_SEEN_AT_STATES", "60"),
];

struct Run {
    report: Value,
    events: Vec<Value>,
}

fn run(model: &str, workers: &str, settings: &[(&str, &str)], extra: &[&str]) -> Run {
    static RUN: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let log = std::env::temp_dir().join(format!(
        "talia-oid-graph-{}-{}.jsonl",
        std::process::id(),
        RUN.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
    ));
    let _ = std::fs::remove_file(&log);
    let cache = std::env::temp_dir().join(format!("talia-oid-graph-{}", std::process::id()));
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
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
        .envs(settings.iter().copied())
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    let report: Value = serde_json::from_str(&text).unwrap_or_else(|error| {
        panic!(
            "{error}: {text}\n{}",
            String::from_utf8_lossy(&output.stderr)
        )
    });
    let events = std::fs::read_to_string(&log)
        .unwrap_or_default()
        .lines()
        .filter_map(|line| serde_json::from_str(line).ok())
        .collect();
    let _ = std::fs::remove_file(&log);
    Run { report, events }
}

fn edge_targets(run: &Run) -> String {
    run.report["optimize"]
        .as_array()
        .and_then(|choices| choices.iter().find(|c| c["setting"] == "edge targets"))
        .map(|c| c["choice"].as_str().unwrap().to_string())
        .unwrap_or_default()
}

pub(super) fn graph_values(graph: &Value) -> (Vec<String>, Vec<(String, String, String)>) {
    let values = graph["values"].as_array().unwrap();
    let render = |state: &Value| -> String {
        state
            .as_array()
            .unwrap()
            .iter()
            .enumerate()
            .map(|(variable, at)| values[variable][at.as_u64().unwrap() as usize].to_string())
            .collect::<Vec<_>>()
            .join(",")
    };
    let states: Vec<String> = graph["states"]
        .as_array()
        .unwrap()
        .iter()
        .map(render)
        .collect();
    let actions: Vec<String> = graph["actions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|a| a["action"].as_str().unwrap().to_string())
        .collect();
    let mut edges: Vec<_> = graph["edges"]
        .as_array()
        .unwrap()
        .chunks(3)
        .map(|e| {
            (
                states[e[0].as_u64().unwrap() as usize].clone(),
                states[e[1].as_u64().unwrap() as usize].clone(),
                actions[e[2].as_u64().unwrap() as usize].clone(),
            )
        })
        .collect();
    edges.sort();
    let mut sorted = states;
    sorted.sort();
    (sorted, edges)
}

fn graph_by_value(run: &Run) -> (Vec<String>, (Vec<String>, Vec<(String, String, String)>)) {
    let verdicts = run.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| format!("{} {}", job["property"], job["actual"]))
        .collect();
    assert!(
        run.report["graph"].is_object(),
        "no graph: {:#}",
        run.report["jobs"]
    );
    (verdicts, graph_values(&run.report["graph"]))
}

fn same_graph(model: &str, workers: &str, settings: &[(&str, &str)], mode: &[&str]) -> (Run, Run) {
    let on = run(model, workers, settings, mode);
    let mut off_args = mode.to_vec();
    off_args.extend(["--disable-opt", "edge-ids-at-once"]);
    let off = run(model, workers, settings, &off_args);
    assert_eq!(
        edge_targets(&on),
        "at once",
        "{model} {mode:?} w{workers}: {:#}",
        on.report["optimize"]
    );
    assert_eq!(edge_targets(&off), "sorted", "{model} {mode:?} w{workers}");
    assert_eq!(
        graph_by_value(&on),
        graph_by_value(&off),
        "{model} {mode:?} w{workers} {settings:?}: the graph of the at-once route differs from the sorted one"
    );
    (on, off)
}

#[test]
fn the_graph_of_the_at_once_route_equals_the_sorted_graph_in_memory() {
    for model in MODELS {
        for mode in MODES {
            for workers in ["1", "4", "8"] {
                same_graph(model, workers, &[], mode);
            }
        }
    }
}

#[test]
fn the_graph_of_the_at_once_route_equals_the_sorted_graph_with_the_move() {
    for model in MODELS {
        for mode in MODES {
            for workers in ["1", "4", "8"] {
                let (on, _) = same_graph(model, workers, &MOVE, mode);
                if workers != "1" {
                    assert!(
                        on.events.iter().any(|e| e["event"] == "seen_move"),
                        "{model} {mode:?} w{workers}: the seen set did not move"
                    );
                }
            }
        }
    }
}

fn stripped(run: &Run) -> Value {
    fn strip(value: &Value) -> Value {
        match value {
            Value::Object(map) => Value::Object(
                map.iter()
                    .filter(|(key, _)| {
                        !["ms", "time", "seconds", "elapsed", "duration"]
                            .iter()
                            .any(|part| key.contains(part))
                    })
                    .map(|(key, value)| (key.clone(), strip(value)))
                    .collect(),
            ),
            Value::Array(items) => Value::Array(items.iter().map(strip).collect()),
            other => other.clone(),
        }
    }
    let mut report = strip(&run.report);
    report.as_object_mut().unwrap().remove("optimize");
    report
}

#[test]
fn deterministic_graph_is_the_sorted_graph_on_the_at_once_route_in_exact_mode() {
    for model in MODELS {
        for settings in [&[][..], &MOVE[..]] {
            let name = format!("{model} {settings:?}");
            let sorted = run(
                model,
                "1",
                settings,
                &[
                    "--exact",
                    "--deterministic",
                    "--disable-opt",
                    "deterministic-at-once",
                ],
            );
            assert_eq!(edge_targets(&sorted), "sorted", "{name}");
            assert!(sorted.report["graph"].is_object(), "{name}: no graph");
            let want = stripped(&sorted);
            for workers in ["1", "2", "4", "8"] {
                for round in 0..3 {
                    let found = run(model, workers, settings, &["--exact", "--deterministic"]);
                    assert_eq!(edge_targets(&found), "at once", "{name} {workers}");
                    assert_eq!(
                        stripped(&found),
                        want,
                        "{name} {workers} workers, round {round}"
                    );
                }
            }
        }
    }
    let fingerprint = run(MODELS[0], "4", &[], &["--deterministic"]);
    assert_eq!(edge_targets(&fingerprint), "at once", "fingerprint");
}

#[test]
fn a_state_limit_leaves_no_edge_to_a_missing_state() {
    for mode in MODES {
        let mut args = mode.to_vec();
        args.extend(["--max-states", "40"]);
        let r = run(MODELS[0], "4", &[], &args);
        if r.report["graph"].is_object() {
            let graph = &r.report["graph"];
            let states = graph["states"].as_array().unwrap().len() as u64;
            for edge in graph["edges"].as_array().unwrap().chunks(3) {
                assert!(
                    edge[0].as_u64().unwrap() < states && edge[1].as_u64().unwrap() < states,
                    "{mode:?}"
                );
            }
        }
    }
}
