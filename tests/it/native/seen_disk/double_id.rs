use super::*;
use std::collections::BTreeMap;

const LIVE: &str = "tests/fixtures/seen_disk/live_edges.tal";
const WIDE: &str = "tests/fixtures/live_cov/edges_wide.tal";
const TWINS: &str = "tests/fixtures/live_cov/edges_twins.tal";
const OFF: [&str; 2] = ["--disable-opt", "edge-ids-at-once"];
const ORDERED: [&str; 2] = ["--disable-opt", "seen-disk"];
const FACTS: (&str, &str) = ("TALIA_TEST_LIVENESS_EDGE_FACTS", "1");
const PROBE: (&str, &str) = ("TALIA_TEST_PUBLICATION_ORDER", "1");
const MOVE_AT_20: (&str, &str) = ("TALIA_TEST_SEEN_AT_STATES", "20");
const WORKERS: [&str; 3] = ["1", "4", "8"];
const SPECS: [&str; 2] = ["unfair", "fair_steps"];

fn with<'a>(args: &[&'a str], more: &[&'a str]) -> Vec<&'a str> {
    let mut all = args.to_vec();
    all.extend_from_slice(more);
    all
}

fn ended(run: Run, name: &str) -> Run {
    for job in run.report["jobs"].as_array().unwrap() {
        assert_ne!(
            job["actual"], "ToolError",
            "{name}: {}: {}",
            job["property"], job["error"]
        );
        if job["actual"] == "Counterexample" {
            let replay = &job["replay"];
            assert!(
                replay["checked"] == true
                    && replay["path"] == true
                    && replay["property"] == true
                    && replay["fairness"] == true
                    && replay.get("not_checked").is_none()
                    && replay.get("fault").is_none(),
                "{name}: {}: partial replay {replay}",
                job["property"]
            );
        }
    }
    run
}

fn edge_targets(run: &Run) -> Vec<String> {
    run.events("search_route")
        .iter()
        .map(|event| event["edge_targets"].as_str().unwrap_or("-").to_string())
        .collect()
}

fn edges_by_fingerprint(run: &Run) -> Vec<String> {
    let mut fingerprints = BTreeMap::new();
    for event in run.events("observed_publication") {
        fingerprints.insert(event["id"].as_u64().unwrap(), event["fp"].to_string());
    }
    let initial = run.events("initial")[0]["states"].as_u64().unwrap();
    let name = |id: &Value| {
        let id = id.as_u64().unwrap();
        match fingerprints.get(&id) {
            Some(fingerprint) => fingerprint.clone(),
            None if id < initial => format!("initial {id}"),
            None => format!("id {id} unpublished"),
        }
    };
    let mut edges: Vec<String> = run
        .events("liveness_published_edge")
        .iter()
        .map(|event| {
            let source = match event["source"].as_u64() {
                Some(_) => name(&event["source"]),
                None => "stutter".to_string(),
            };
            format!(
                "{source} -> {} {} {}",
                name(&event["target"]),
                event["flags"],
                event["steps"]
            )
        })
        .collect();
    edges.sort();
    edges
}

#[test]
fn the_new_route_gives_the_edges_of_todays_protocol_by_fingerprint() {
    for model in [LIVE, WIDE] {
        for spec in SPECS {
            for workers in WORKERS {
                let name = format!("{model} {spec} {workers}");
                let args = ["--scenario", spec, "--workers", workers, "--exact"];
                let settings = [FACTS, PROBE];
                let on = ended(run(model, &args, &settings), &name);
                let off = ended(run(model, &with(&args, &OFF), &settings), &name);
                assert_eq!(edge_targets(&on), ["at once"], "{name}");
                assert_eq!(edge_targets(&off), ["sorted"], "{name}");
                assert!(
                    on.events("seen_move").is_empty(),
                    "{name}: the new route moved"
                );
                let (on_edges, off_edges) = (edges_by_fingerprint(&on), edges_by_fingerprint(&off));
                assert!(!on_edges.is_empty(), "{name}: no edge published");
                assert!(
                    on_edges.iter().all(|edge| !edge.contains("unpublished")),
                    "{name}"
                );
                assert_eq!(on_edges, off_edges, "{name}: the edges differ");
                assert_eq!(on.code, off.code, "{name}");
                let traces = workers == "1";
                assert_eq!(results(&on, traces), results(&off, traces), "{name}");
            }
        }
    }
}

#[test]
fn a_run_that_must_move_hands_over_and_gives_the_same_report() {
    let cases: [(&str, &str, Vec<(&str, &str)>, bool); 4] = [
        (
            "spill at a level top",
            LIVE,
            vec![SPILL_AT, MOVE_AT_20],
            false,
        ),
        (
            "spill and chunks",
            LIVE,
            vec![SPILL_AT, CHUNK, MOVE_AT_20],
            false,
        ),
        (
            "inside a level",
            WIDE,
            vec![
                ("TALIA_TEST_SPILL_AT_STATES", "1500"),
                ("TALIA_TEST_LEVEL_JOIN", "50"),
                ("TALIA_TEST_RAM_WIDE", "100000"),
            ],
            true,
        ),
        (
            "twins",
            TWINS,
            vec![
                ("TALIA_TEST_SEEN_FP_BITS", "16"),
                ("TALIA_TEST_SPILL_AT_STATES", "2000"),
            ],
            false,
        ),
    ];
    for (case, model, settings, inside) in cases {
        for spec in SPECS {
            for workers in WORKERS {
                let name = format!("{case} {spec} {workers}");
                let args = ["--scenario", spec, "--workers", workers, "--exact"];
                let on = ended(run(model, &args, &settings), &name);
                let off = ended(run(model, &with(&args, &OFF), &settings), &name);
                let plain: Vec<_> = settings
                    .iter()
                    .filter(|(setting, _)| *setting != "TALIA_TEST_SEEN_FP_BITS")
                    .copied()
                    .collect();
                let ordered = ended(run(model, &with(&args, &ORDERED), &plain), &name);
                assert_eq!(edge_targets(&on), ["at once"], "{name}");
                assert!(!on.events("seen_move").is_empty(), "{name}: no hand-over");
                if inside {
                    assert!(
                        !on.events("level_move").is_empty(),
                        "{name}: no move inside a level"
                    );
                }
                let traces = workers == "1";
                assert_eq!(results(&on, traces), results(&off, traces), "{name}: off");
                assert_eq!(
                    results(&on, traces),
                    results(&ordered, traces),
                    "{name}: ordered"
                );
            }
        }
    }
}

#[test]
fn the_trace_rows_of_the_new_route_keep_the_invariants_of_the_model() {
    let dir = std::env::temp_dir().join(format!("talia-di-a-trace-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    for (case, settings) in [
        ("in memory", vec![]),
        ("with the hand-over", vec![SPILL_AT, MOVE_AT_20]),
    ] {
        let trace = dir.join(format!("{}.jsonl", case.replace(' ', "-")));
        let _ = std::fs::remove_file(&trace);
        let mut all = vec![("TALIA_TEST_EDGE_TRACE", trace.to_str().unwrap())];
        all.extend(settings.iter().copied());
        let args = ["--scenario", "fair_steps", "--workers", "4", "--exact"];
        let on = ended(run(LIVE, &args, &all), case);
        let states = on.report["jobs"][0]["states"].as_u64().unwrap();
        let rows: Vec<Value> = std::fs::read_to_string(&trace)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        let edge_rows: Vec<&Value> = rows.iter().filter(|row| row["row"] == "edge").collect();
        let at_once: Vec<&&Value> = edge_rows
            .iter()
            .filter(|row| row["place"] == "at_once")
            .collect();
        assert!(!at_once.is_empty(), "{case}: no at-once row");
        assert!(
            edge_rows.iter().all(|row| row["place"] != "memory"),
            "{case}: a memory row"
        );
        let mut seen_edges = std::collections::BTreeSet::new();
        let mut id_of = BTreeMap::new();
        for row in &at_once {
            let (source, t) = (row["source"].as_u64().unwrap(), row["t"].as_u64().unwrap());
            assert!(
                seen_edges.insert((source, t)),
                "{case}: edge ({source}, {t}) twice"
            );
            let target = row["target"].as_u64().unwrap();
            assert!(
                target < states,
                "{case}: target {target} outside the {states} states"
            );
            let key = format!("{} {}", row["fp"], row["key"]);
            assert_eq!(
                *id_of.entry(key.clone()).or_insert(target),
                target,
                "{case}: {key} has two IDs"
            );
        }
        let ids: std::collections::BTreeSet<_> = id_of.values().collect();
        assert_eq!(ids.len(), id_of.len(), "{case}: two states share an ID");
        let disk = edge_rows
            .iter()
            .filter(|row| row["place"] == "disk")
            .count();
        if case == "in memory" {
            assert_eq!(disk, 0, "{case}");
            assert_eq!(
                at_once.len() as u64,
                on.report["jobs"][0]["transitions"].as_u64().unwrap(),
                "{case}: an edge lost"
            );
        } else {
            assert!(disk > 0, "{case}: no disk row after the hand-over");
            assert_eq!(
                (at_once.len() + disk) as u64,
                on.report["jobs"][0]["transitions"].as_u64().unwrap(),
                "{case}: an edge lost or doubled"
            );
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn the_state_limit_stops_the_new_route_as_it_stops_todays() {
    for workers in ["1", "4"] {
        let args = [
            "--scenario",
            "fair_steps",
            "--workers",
            workers,
            "--exact",
            "--max-states",
            "100",
        ];
        let on = run(LIVE, &args, &[]);
        let off = run(LIVE, &with(&args, &OFF), &[]);
        let name = format!("max-states {workers}");
        assert_eq!(edge_targets(&on), ["at once"], "{name}");
        let incomplete = |run: &Run| run.report["jobs"][0]["incomplete"].clone();
        assert_eq!(
            incomplete(&on)["budget"],
            "max_states",
            "{name}: {}",
            on.report["jobs"][0]
        );
        assert_eq!(incomplete(&on)["states"], 100, "{name}");
        assert_eq!(
            incomplete(&on)["states"],
            incomplete(&off)["states"],
            "{name}"
        );
        assert_eq!(actuals(&on), actuals(&off), "{name}");
    }
}

#[test]
fn the_new_route_publishes_the_states_in_id_order_at_many_workers() {
    const FAULT_MODEL: &str = "tests/fixtures/live_cov/cf1s_small.tal";
    let mut unsorted_runs = 0;
    for workers in ["4", "8"] {
        let args = ["--workers", workers, "--exact"];
        let off = ended(run(FAULT_MODEL, &with(&args, &OFF), &[]), "cf1s_small off");
        for round in 0..10 {
            let name = format!("cf1s_small {workers} workers, round {round}");
            let on = ended(run(FAULT_MODEL, &args, &[]), &name);
            assert_eq!(edge_targets(&on), ["at once"], "{name}");
            unsorted_runs += usize::from(!on.events("pending_unsorted").is_empty());
            assert_eq!(on.code, off.code, "{name}");
            assert_eq!(results(&on, false), results(&off, false), "{name}");
            assert_eq!(
                actuals(&on)[1..3],
                ["Holds", "Holds"],
                "{name}: {:?}",
                actuals(&on)
            );
        }
    }
    assert!(
        unsorted_runs > 0,
        "no merge met an unsorted list: the race did not happen"
    );
}
