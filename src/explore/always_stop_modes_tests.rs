use super::*;
use serde_json::{Value as Json, json};

#[test]
fn always_state_symmetry_and_spill_replay_as_safety() {
    let source = "type Node { A\n B }\nconst nodes = Node\nstate on[nodes]: Bool\nstate count: Int\ninit { on = {node in nodes |-> False}\n count = 0 }\naction set(node: Node) { require !on[node]\n next { on'[node] = True\n count' = count + 1 } }\nstep { choose node in nodes { set(node) } }\ninvariant small_i { count < 2 }\ntemporal small_t { always { count < 2 } }\nspec main {\n symmetric nodes\n allow Deadlock\n expect Counterexample for small_i, small_t\n}\n";
    let (checked, compilation) = compile(source);
    let jobs = &compilation.artifacts.jobs;
    for workers in [1, 4] {
        for fingerprint in [false, true] {
            for spill in [false, true] {
                let arena = ValueArena::default();
                let explorer = Explorer::new(&compilation.source, &checked, &arena);
                let symmetry_job = jobs
                    .iter()
                    .find(|job| job.symmetry.as_ref().is_some_and(|s| s.applied))
                    .unwrap();
                let group = SymmetryGroup::from_job(&explorer, symmetry_job, true).unwrap();
                let root = std::env::temp_dir().join(format!(
                    "talia-always-stop-{}-{}-{}-{}",
                    std::process::id(),
                    workers,
                    fingerprint,
                    spill
                ));
                if spill {
                    fs::create_dir_all(&root).unwrap();
                }
                let options = Options {
                    workers,
                    fingerprint,
                    memory_limit_mb: spill.then_some(0),
                    disk_limit_bytes: Some(16 * 1024 * 1024),
                    spill_directory: spill.then_some(root.clone()),
                    ..Options::default()
                };
                let mut graph =
                    explore_graph(&explorer, "main", jobs, Some(&group), None, &options);
                assert!(graph.error.is_none(), "{:?}", graph.error);
                assert_eq!(graph.spill.is_some(), spill);
                inject(&mut graph, "timeout", &explorer);
                let safety = report(&explorer, &checked, jobs, &graph, "small_i", None, false);
                let temporal = report(&explorer, &checked, jobs, &graph, "small_t", None, false);
                same_witness(&safety, &temporal);
                drop(graph);
                if spill {
                    fs::remove_dir_all(&root).unwrap();
                }
            }
        }
    }
}

fn output(checked: &Checked, jobs: Vec<JobReport>) -> Report {
    Report {
        stopped: None,
        jobs,
        warnings: vec![],
        bound: None,
        graph: None,
        graph_omitted: None,
        graph_dir: None,
        selection: None,
        comparison: None,
        names: checked.names.clone(),
        clauses: vec![],
    }
}

#[test]
fn always_state_json_and_text_golden_and_expectations() {
    let (checked, compilation) = compile(MODEL);
    let jobs = &compilation.artifacts.jobs;
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let mut graph = explore_graph(&explorer, "main", jobs, None, None, &Options::default());
    inject(&mut graph, "timeout", &explorer);
    let stopped = report(&explorer, &checked, jobs, &graph, "small_t", None, false);
    let wire = serde_json::to_value(&stopped).unwrap();
    let steps: Vec<_> = wire["trace"]["steps"]
        .as_array()
        .unwrap()
        .iter()
        .map(|step| {
            json!({ "index": step["index"], "initial": step["initial"],
            "action": step["action"]["name"], "changes": step["changes"] })
        })
        .collect();
    let mut projection = serde_json::Map::new();
    for field in [
        "property",
        "expected",
        "actual",
        "matched",
        "reason",
        "error",
        "states",
        "transitions",
        "replay",
    ] {
        projection.insert(field.into(), wire[field].clone());
    }
    projection.insert(
        "trace".into(),
        json!({ "steps": steps, "end": wire["trace"]["end"] }),
    );
    let golden: Json =
        serde_json::from_str(include_str!("../../tests/golden/always_stop.json")).unwrap();
    assert_eq!(Json::Object(projection), golden);
    let text = output(&checked, vec![stopped.clone()]).human();
    assert!(text.contains("✓ small_t has a counterexample"), "{text}");
    assert!(
        text.contains(
            "the search stopped at the timeout; this result is what it found before the stop"
        ),
        "{text}"
    );
    let mut holds = job(jobs, "small_t").clone();
    holds.expected = Outcome::Holds;
    let mismatch = report_job(
        &explorer, &checked, &holds, &graph, false, false, None, false, None,
    );
    assert_eq!(mismatch.actual, Actual::Counterexample);
    assert!(!mismatch.matched);
    let text = output(&checked, vec![mismatch]).human();
    assert!(
        text.contains("expected Holds, got Counterexample, and the search stopped"),
        "{text}"
    );
    let mut alone = output(&checked, vec![stopped]);
    assert!(
        alone.jobs[0].matched,
        "a kept, expected counterexample is matched alone"
    );
    assert!(alone.matched());
    alone.stopped = Some(trace::Stopped {
        cause: "the timeout".into(),
        fails: true,
    });
    assert!(!alone.matched(), "the stop of the run fails the run");
}

#[test]
fn always_state_auxiliary_check_does_not_stop_or_replace_completed_errors() {
    let source = MODEL
        .replace(
            "invariant small_i { x < 5 }",
            "invariant small_i { x >= 0 }",
        )
        .replace("always { x < 5 }", "always { 1 // (7 - x) > 0 }");
    let (checked, compilation) = compile(&source);
    let jobs = &compilation.artifacts.jobs;
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    for stop_at_first in [false, true] {
        let graph = explore_graph(
            &explorer,
            "main",
            jobs,
            None,
            None,
            &Options {
                stop_at_first,
                ..Options::default()
            },
        );
        assert!(graph.error.is_none(), "{:?}", graph.error);
        assert!(graph.stopped_job.is_none());
        assert_eq!(graph.states.len(), 4);
    }
}
