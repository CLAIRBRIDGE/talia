use super::*;
use std::collections::{BTreeMap, BTreeSet, HashMap};

const LIVE: &str = "tests/fixtures/seen_disk/live_edges.tal";
const COLLIDE: &str = "tests/fixtures/seen_disk/collide.tal";
const FP16: (&str, &str) = ("TALIA_TEST_SEEN_FP_BITS", "16");
const MOVE_AT: (&str, &str) = ("TALIA_TEST_SEEN_AT_STATES", "20");
const CHUNK3: (&str, &str) = ("TALIA_TEST_LEVEL_CHUNK", "3");

#[derive(Clone, Copy)]
struct Want {
    at_once: bool,
    memory: bool,
    disk: bool,
    twins: bool,
}

type Target = (String, String);

#[derive(Default)]
struct Facts {
    by_state: BTreeMap<Target, u64>,
    edges: usize,
}

struct Trace {
    run: Run,
    facts: Facts,
}

fn trace_path() -> PathBuf {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let n = NEXT.fetch_add(1, Ordering::Relaxed);
    let path = std::env::temp_dir().join(format!("talia-et-{}-{n}.jsonl", std::process::id()));
    let _ = std::fs::remove_file(&path);
    path
}

fn twin_model() -> PathBuf {
    let mut text = std::fs::read_to_string(COLLIDE).unwrap();
    text.push_str(
        "\ntemporal total { always { eventually { x < width } } }\nspec live {\n  allow Deadlock\n  check total\n}\n",
    );
    let path =
        std::env::temp_dir().join(format!("talia-edge-trace-twins-{}.tal", std::process::id()));
    std::fs::write(&path, text).unwrap();
    path
}

fn id_of(value: &Value) -> u64 {
    value
        .as_u64()
        .unwrap_or_else(|| panic!("not an ID: {value}"))
}

fn traced(
    model: &str,
    args: &[&str],
    settings: &[(&str, &str)],
    property: &str,
    want: Want,
) -> Trace {
    let name = format!("{model} {args:?} {settings:?}");
    let file = trace_path();
    let file_text = file.to_str().unwrap().to_string();
    let mut all = settings.to_vec();
    all.push(("TALIA_TEST_EDGE_TRACE", &file_text));
    all.push(("TALIA_TEST_PUBLICATION_ORDER", "1"));
    let mut args = args.to_vec();
    args.extend(["--property", property]);
    let run = run(model, &args, &all);

    let jobs: Vec<&Value> = run.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|job| job["property"] == property && job["actual"] != "NotChecked")
        .collect();
    assert_eq!(jobs.len(), 1, "{name}: {}", run.report);
    let job = jobs[0];
    assert!(
        job["actual"] == "Holds" || job["actual"] == "Counterexample",
        "{name}: {job}"
    );
    let states = job["states"].as_u64().unwrap();
    let transitions = job["transitions"].as_u64().unwrap();

    let mut published: HashMap<u64, u128> = HashMap::new();
    for event in run.events("observed_publication") {
        let fp = (u128::from(event["fp"][0].as_u64().unwrap()) << 64)
            | u128::from(event["fp"][1].as_u64().unwrap());
        let id = id_of(&event["id"]);
        assert!(
            published.insert(id, fp).is_none(),
            "{name}: the store published ID {id} twice"
        );
    }
    assert!(
        published.keys().all(|id| *id < states),
        "{name}: an ID over the {states} states was published"
    );
    let unpublished: BTreeSet<u64> = (0..states)
        .filter(|id| !published.contains_key(id))
        .collect();
    assert!(
        unpublished.len() <= 4,
        "{name}: {} IDs of {states} states were not published: {unpublished:?}",
        unpublished.len()
    );

    let text = std::fs::read_to_string(&file)
        .unwrap_or_else(|error| panic!("{name}: no trace file: {error}"));
    let _ = std::fs::remove_file(&file);
    let mut seen_rows: BTreeSet<(u64, u64)> = BTreeSet::new();
    let (mut memory, mut at_once, mut disk_rows) = (0usize, 0usize, 0usize);
    let mut after_the_move = false;
    let mut answers: Vec<u64> = Vec::new();
    let mut delivered: Vec<u64> = Vec::new();
    let mut by_state: BTreeMap<Target, u64> = BTreeMap::new();
    let mut by_id: HashMap<u64, Target> = HashMap::new();
    let mut state_gets_id = |at: &str, fp: &str, key: &str, id: u64| {
        let state = (fp.to_string(), key.to_string());
        assert!(
            id < states,
            "{name}: {at}: the ID {id} is over the {states} states"
        );
        match published.get(&id) {
            Some(published_fp) => assert_eq!(
                published_fp.to_string(),
                fp,
                "{name}: {at}: ID {id} was published with another fingerprint than the row"
            ),
            None => assert!(unpublished.contains(&id), "{name}: {at}"),
        }
        if let Some(held) = by_state.insert(state.clone(), id) {
            assert_eq!(
                held, id,
                "{name}: {at}: the state {state:?} got the IDs {held} and {id}"
            );
        }
        if let Some(held) = by_id.insert(id, state.clone()) {
            assert_eq!(held, state, "{name}: {at}: two full states got the ID {id}");
        }
    };
    for line in text.lines() {
        let row: Value =
            serde_json::from_str(line).unwrap_or_else(|error| panic!("{name}: {error}: {line}"));
        match (row["row"].as_str().unwrap(), row["place"].as_str().unwrap()) {
            ("edge", place @ ("memory" | "at_once")) => {
                if place == "at_once" {
                    assert!(
                        !after_the_move,
                        "{name}: an at_once row after the move: {line}"
                    );
                    at_once += 1;
                } else {
                    memory += 1;
                }
                let (source, t) = (id_of(&row["source"]), id_of(&row["t"]));
                assert!(source < states, "{name}: source {source}");
                assert!(
                    seen_rows.insert((source, t)),
                    "{name}: the edge ({source}, {t}) was resolved twice"
                );
                let id = id_of(&row["target"]);
                state_gets_id(
                    &format!("{place} edge ({source}, {t})"),
                    row["fp"].as_str().unwrap(),
                    row["key"].as_str().unwrap(),
                    id,
                );
            }
            ("lookup", "disk") => {
                after_the_move = true;
                let id = row["id"]
                    .as_u64()
                    .unwrap_or_else(|| panic!("{name}: the lookup found no state: {row}"));
                answers.push(id);
                state_gets_id(
                    "disk lookup",
                    row["fp"].as_str().unwrap(),
                    row["key"].as_str().unwrap_or(""),
                    id,
                );
            }
            ("edge", "disk") => {
                after_the_move = true;
                disk_rows += 1;
                let (source, t) = (id_of(&row["source"]), id_of(&row["t"]));
                assert!(source < states, "{name}: source {source}");
                assert!(
                    seen_rows.insert((source, t)),
                    "{name}: the edge ({source}, {t}) was resolved twice"
                );
                delivered.push(id_of(&row["target"]));
            }
            other => panic!("{name}: a line of unknown kind {other:?}: {line}"),
        }
    }
    answers.sort_unstable();
    answers.dedup();
    delivered.sort_unstable();
    delivered.dedup();
    assert_eq!(
        answers, delivered,
        "{name}: the answers of the lookup are not the delivered targets"
    );
    assert_eq!(
        memory + at_once + disk_rows,
        transitions as usize,
        "{name}: {at_once} rows at once, {memory} from memory and {disk_rows} from disk, {transitions} transitions"
    );
    assert_eq!(seen_rows.len(), transitions as usize, "{name}");
    assert_eq!(at_once > 0, want.at_once, "{name}: rows at once: {at_once}");
    assert_eq!(
        memory > 0,
        want.memory,
        "{name}: rows from memory: {memory}"
    );
    assert_eq!(
        disk_rows > 0,
        want.disk,
        "{name}: rows from disk: {disk_rows}"
    );
    if want.disk {
        assert!(
            !run.events("seen_move").is_empty(),
            "{name}: the seen set did not move"
        );
    } else {
        assert!(
            run.events("seen_move").is_empty(),
            "{name}: the seen set moved"
        );
    }
    let mut keys_of_fp: HashMap<&String, BTreeSet<&String>> = HashMap::new();
    for (fp, key) in by_state.keys() {
        keys_of_fp.entry(fp).or_default().insert(key);
    }
    let twins = keys_of_fp.values().filter(|keys| keys.len() > 1).count();
    assert_eq!(
        twins > 0,
        want.twins,
        "{name}: fingerprints with two full states: {twins}"
    );
    Trace {
        run,
        facts: Facts {
            by_state,
            edges: memory + at_once + disk_rows,
        },
    }
}

const MEMORY: Want = Want {
    at_once: true,
    memory: false,
    disk: false,
    twins: false,
};
const MOVED: Want = Want {
    at_once: true,
    memory: false,
    disk: true,
    twins: false,
};
const SORTED: Want = Want {
    at_once: false,
    memory: true,
    disk: false,
    twins: false,
};

#[test]
fn the_trace_of_the_edge_targets_keeps_the_model_invariants() {
    for mode in ["--exact", "--fingerprint"] {
        for workers in ["1", "4"] {
            let args = ["--scenario", "fair_steps", "--workers", workers, mode];
            let ram = traced(LIVE, &args, &[], "a_returns", MEMORY);
            let mut sorted_args = args.to_vec();
            sorted_args.extend(["--disable-opt", "edge-ids-at-once"]);
            let sorted = traced(LIVE, &sorted_args, &[], "a_returns", SORTED);
            let name = format!("{mode} {workers} workers at once against sorted");
            assert_eq!(ram.facts.edges, sorted.facts.edges, "{name}");
            let answers = |run: &Run| -> Vec<(Value, Value, Value)> {
                run.report["jobs"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|job| {
                        (
                            job["actual"].clone(),
                            job["states"].clone(),
                            job["transitions"].clone(),
                        )
                    })
                    .collect()
            };
            assert_eq!(answers(&ram.run), answers(&sorted.run), "{name}");
            let full_states =
                |facts: &Facts| facts.by_state.keys().cloned().collect::<BTreeSet<_>>();
            assert_eq!(
                full_states(&ram.facts),
                full_states(&sorted.facts),
                "{name}"
            );
            let moved = traced(LIVE, &args, &[SPILL_AT, MOVE_AT], "a_returns", MOVED);
            let chunked = traced(
                LIVE,
                &args,
                &[SPILL_AT, MOVE_AT, CHUNK3],
                "a_returns",
                MOVED,
            );
            for (case, trace) in [("moved", &moved), ("chunked", &chunked)] {
                let name = format!("{mode} {workers} workers {case}");
                assert_eq!(trace.facts.edges, ram.facts.edges, "{name}");
                assert_eq!(
                    results(&trace.run, workers == "1"),
                    results(&ram.run, workers == "1"),
                    "{name}"
                );
                if workers == "1" {
                    assert_eq!(
                        trace.facts.by_state, ram.facts.by_state,
                        "{name}: the IDs differ from the run in memory"
                    );
                } else {
                    let states =
                        |facts: &Facts| facts.by_state.keys().cloned().collect::<BTreeSet<_>>();
                    assert_eq!(states(&trace.facts), states(&ram.facts), "{name}");
                }
            }
        }
    }
}

#[test]
fn the_trace_of_the_edge_targets_keeps_twins_apart() {
    let model = twin_model();
    let model = model.to_str().unwrap();
    let twins = Want {
        at_once: true,
        memory: false,
        disk: false,
        twins: true,
    };
    let twins_moved = Want {
        at_once: true,
        memory: false,
        disk: true,
        twins: true,
    };
    let chunk = ("TALIA_TEST_LEVEL_CHUNK", "7");
    for workers in ["1", "4"] {
        let args = ["--workers", workers, "--exact"];
        let ram = traced(model, &args, &[FP16], "total", twins);
        let moved = traced(
            model,
            &args,
            &[FP16, SPILL_AT, chunk, ("TALIA_TEST_SEEN_AT_STATES", "100")],
            "total",
            twins_moved,
        );
        assert_eq!(moved.facts.edges, ram.facts.edges, "{workers} workers");
        if workers == "1" {
            assert_eq!(
                moved.facts.by_state, ram.facts.by_state,
                "{workers} workers: the IDs differ from the run in memory"
            );
        }
    }
    let _ = std::fs::remove_file(model);
}
