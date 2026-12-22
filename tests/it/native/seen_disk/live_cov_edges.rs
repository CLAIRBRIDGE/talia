use super::*;

use std::collections::BTreeMap;

const LIVE: &str = "tests/fixtures/seen_disk/live_edges.tal";
const TWINS: &str = "tests/fixtures/live_cov/edges_twins.tal";
const WIDE: &str = "tests/fixtures/live_cov/edges_wide.tal";
const FACTS: (&str, &str) = ("TALIA_TEST_LIVENESS_EDGE_FACTS", "1");
const MOVE_AT_20: (&str, &str) = ("TALIA_TEST_SEEN_AT_STATES", "20");
const FP16: (&str, &str) = ("TALIA_TEST_SEEN_FP_BITS", "16");

fn with<'a>(args: &[&'a str], more: &[&'a str]) -> Vec<&'a str> {
    let mut all = args.to_vec();
    all.extend_from_slice(more);
    all
}

fn edge_sets(run: &Run) -> BTreeMap<String, Vec<String>> {
    let graph = &run.report["graph"];
    assert!(graph.is_object(), "no graph: {}", run.report);
    let values = graph["values"].as_array().unwrap();
    let state = |id: &Value| -> String {
        graph["states"][id.as_u64().unwrap() as usize]
            .as_array()
            .unwrap()
            .iter()
            .enumerate()
            .map(|(variable, index)| values[variable][index.as_u64().unwrap() as usize].to_string())
            .collect::<Vec<_>>()
            .join(",")
    };
    let mut sets = BTreeMap::<String, Vec<String>>::new();
    for event in run.events("liveness_published_edge") {
        let target = state(&event["target"]);
        let source = match event["source"].as_u64() {
            Some(_) => state(&event["source"]),
            None => format!("stutter {target}"),
        };
        sets.entry(source)
            .or_default()
            .push(format!("{target} {} {}", event["flags"], event["steps"]));
    }
    sets.values_mut().for_each(|edges| edges.sort());
    sets
}

fn checked(run: Run, name: &str) -> Run {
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

fn rules(run: &Run) -> Vec<String> {
    run.events("seen_move")
        .iter()
        .map(|event| event["rule"].as_str().unwrap_or("").to_string())
        .collect()
}

fn same_edges(
    model: &str,
    args: &[&str],
    settings: &[(&str, &str)],
    baseline_settings: &[(&str, &str)],
    name: &str,
) -> Run {
    let wide = name.contains("wide")
        || settings
            .iter()
            .any(|(name, _)| *name == "TALIA_TEST_RAM_WIDE");
    let args = if wide {
        with(args, &["--graph", "--disable-opt", "edge-ids-at-once"])
    } else {
        with(args, &["--graph"])
    };
    let mut base_settings = vec![FACTS];
    base_settings.extend_from_slice(baseline_settings);
    let base = checked(
        run(
            model,
            &with(&args, &["--disable-opt", "seen-disk"]),
            &base_settings,
        ),
        name,
    );
    assert!(
        base.events("seen_move").is_empty(),
        "{name}: the baseline moved"
    );
    let mut forced = vec![FACTS];
    forced.extend_from_slice(settings);
    let disk = checked(run(model, &args, &forced), name);
    assert!(!disk.events("seen_move").is_empty(), "{name}: no seen_move");
    let (base_edges, disk_edges) = (edge_sets(&base), edge_sets(&disk));
    assert!(!disk_edges.is_empty(), "{name}: no published edge");
    assert_eq!(disk_edges, base_edges, "{name}: the edges differ");
    assert_eq!(disk.code, base.code, "{name}");
    let workers = args.windows(2).find(|w| w[0] == "--workers").map(|w| w[1]);
    assert_eq!(
        results(&disk, workers == Some("1")),
        results(&base, workers == Some("1")),
        "{name}"
    );
    disk
}

const SPECS: [&str; 2] = ["unfair", "fair_steps"];
const WORKERS: [&str; 3] = ["1", "4", "8"];

#[test]
fn edges_reach_their_own_target_when_two_states_share_a_fingerprint() {
    let ways: [(&str, Vec<(&str, &str)>); 3] = [
        (
            "recent 5",
            vec![SPILL_AT, CHUNK, SEEN_AT, ("--recent-states", "5")],
        ),
        (
            "recent 1500",
            vec![SPILL_AT, CHUNK, SEEN_AT, ("--recent-states", "1500")],
        ),
        ("in memory", vec![("TALIA_TEST_SPILL_AT_STATES", "2000")]),
    ];
    let mut twin_runs = 0;
    for (way, extra) in &ways {
        for spec in SPECS {
            for workers in WORKERS {
                let name = format!("twins {way} {spec} {workers}");
                let args = ["--scenario", spec, "--workers", workers, "--exact"];
                let mut settings = vec![FP16];
                settings.extend_from_slice(extra);
                let disk = same_edges(TWINS, &args, &settings, &[], &name);
                if *way == "in memory" {
                    let first = rules(&disk).first().cloned().unwrap_or_default();
                    assert!(
                        first == "wide" || first == "spill",
                        "{name}: first rule {first}"
                    );
                } else {
                    assert!(
                        disk.confirmed("shared_fp") > 0,
                        "{name}: no twin pair in the passes"
                    );
                }
                twin_runs += 1;
            }
        }
    }
    assert_eq!(twin_runs, 18);
}

#[test]
fn edges_reach_their_target_when_the_ids_come_from_run_pages() {
    for mode in ["--exact", "--fingerprint"] {
        for spec in SPECS {
            for workers in WORKERS {
                let name = format!("pages {mode} {spec} {workers}");
                let args = ["--scenario", spec, "--workers", workers, mode];
                let settings = [
                    SPILL_AT,
                    CHUNK,
                    MOVE_AT_20,
                    ("--recent-states", "5"),
                    ("TALIA_TEST_SEEN_IDS", "check"),
                ];
                let disk = same_edges(LIVE, &args, &settings, &[], &name);
                assert!(
                    !disk.events("seen_sweep").is_empty() || disk.confirmed("seen") > 0,
                    "{name}: no sweep, no candidate found in a run"
                );
                assert!(
                    disk.confirmed("seen") > 0,
                    "{name}: no candidate was found in a run"
                );
            }
        }
    }
}

#[test]
fn edges_reach_their_target_when_the_move_comes_inside_a_level() {
    for mode in ["--exact", "--fingerprint"] {
        for spec in SPECS {
            for workers in WORKERS {
                let name = format!("inside a level {mode} {spec} {workers}");
                let args = ["--scenario", spec, "--workers", workers, mode];
                let settings = [
                    ("TALIA_TEST_SPILL_AT_STATES", "1500"),
                    ("TALIA_TEST_LEVEL_JOIN", "50"),
                    ("TALIA_TEST_RAM_WIDE", "100000"),
                ];
                let disk = same_edges(WIDE, &args, &settings, &[], &name);
                assert!(
                    !disk.events("level_move").is_empty(),
                    "{name}: no level_move"
                );
            }
        }
    }
}

#[test]
fn edges_reach_their_target_when_states_are_late_and_the_buffer_is_small() {
    for (model, extra) in [(LIVE, MOVE_AT_20), (TWINS, SEEN_AT)] {
        for mode in ["--exact", "--fingerprint"] {
            for workers in WORKERS {
                let name = format!("late {model} {mode} {workers}");
                let args = ["--scenario", "fair_steps", "--workers", workers, mode];
                let settings = [SPILL_AT, CHUNK, extra, ("TALIA_TEST_LATE_BUFFER", "96")];
                let disk = same_edges(model, &args, &settings, &[], &name);
                assert!(disk.confirmed("late") > 0, "{name}: no late state");
            }
        }
    }
}

#[test]
fn edges_reach_their_target_after_the_change_at_a_wide_level() {
    for mode in ["--exact", "--fingerprint"] {
        for spec in SPECS {
            for workers in ["4", "8"] {
                let name = format!("wide=1 {mode} {spec} {workers}");
                let args = ["--scenario", spec, "--workers", workers, mode];
                let disk = same_edges(LIVE, &args, &[("TALIA_TEST_RAM_WIDE", "1")], &[], &name);
                assert_eq!(
                    rules(&disk).first().map(String::as_str),
                    Some("wide"),
                    "{name}: {:?}",
                    rules(&disk)
                );
            }
        }
    }
}

#[test]
fn edges_reach_their_target_after_a_real_wide_level() {
    for mode in ["--exact", "--fingerprint"] {
        for spec in SPECS {
            for workers in ["4", "8"] {
                let name = format!("real wide {mode} {spec} {workers}");
                let args = ["--scenario", spec, "--workers", workers, mode];
                let disk = same_edges(WIDE, &args, &[], &[], &name);
                assert_eq!(
                    rules(&disk).first().map(String::as_str),
                    Some("wide"),
                    "{name}: {:?}",
                    rules(&disk)
                );
            }
        }
    }
}

#[test]
fn the_captured_graph_in_fingerprint_mode_keeps_the_ids_through_the_move() {
    for (way, settings, workers) in [
        ("wide", vec![("TALIA_TEST_RAM_WIDE", "1")], vec!["4", "8"]),
        (
            "inside a level",
            vec![
                ("TALIA_TEST_SPILL_AT_STATES", "1500"),
                ("TALIA_TEST_LEVEL_JOIN", "50"),
                ("TALIA_TEST_RAM_WIDE", "100000"),
            ],
            vec!["1", "4", "8"],
        ),
    ] {
        for workers in workers {
            let name = format!("graph fingerprint {way} {workers}");
            let args = [
                "--scenario",
                "safety",
                "--workers",
                workers,
                "--fingerprint",
                "--graph",
            ];
            let base = run(WIDE, &with(&args, &["--disable-opt", "seen-disk"]), &[]);
            let args = if way == "wide" {
                with(&args, &["--disable-opt", "edge-ids-at-once"])
            } else {
                args.to_vec()
            };
            let disk = run(WIDE, &args, &settings);
            assert!(!disk.events("seen_move").is_empty(), "{name}: no seen_move");
            assert!(
                disk.report["clauses"].is_null(),
                "{name}: not a plain fingerprint run"
            );
            assert!(disk.report["graph"].is_object(), "{name}: no graph");
            if way == "wide" {
                assert_eq!(
                    disk.report["graph"], base.report["graph"],
                    "{name}: the graph differs"
                );
            } else {
                assert_eq!(
                    super::oid_graph_ids::graph_values(&disk.report["graph"]),
                    super::oid_graph_ids::graph_values(&base.report["graph"]),
                    "{name}: the graph differs by value"
                );
            }
            assert_eq!(results(&disk, true), results(&base, true), "{name}");
        }
    }
}
