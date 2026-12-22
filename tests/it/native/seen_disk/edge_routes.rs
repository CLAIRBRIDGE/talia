use super::*;

const LIVE_MODELS: [&str; 15] = [
    "tests/fixtures/seen_disk/live_edges.tal",
    "tests/fixtures/seen_disk/live_view.tal",
    "tests/fixtures/seen_disk/live_faults.tal",
    "tests/fixtures/seen_disk/live_refine/model.tal",
    "tests/fixtures/seen_disk/live_refine_ce/model.tal",
    "tests/fixtures/symmetry/temporal-fairness.tal",
    "tests/fixtures/view_seen_disk/unsafe_pair.tal",
    "tests/fixtures/view_seen_disk/safe_unknown.tal",
    "tests/fixtures/discovery/ring_sym.tal",
    "tests/fixtures/discovery/ring_sym_fail.tal",
    "tests/fixtures/discovery/ring_view.tal",
    "tests/fixtures/discovery/ring_view_fail.tal",
    "tests/fixtures/discovery/ring_constraint.tal",
    "tests/fixtures/discovery/ring_constraint_fail.tal",
    "tests/fixtures/discovery/ring_constraint_init.tal",
];
const GRAPH_MODELS: [&str; 2] = [
    "tests/fixtures/report-graph/move.tal",
    "tests/fixtures/report-graph/move_constraint.tal",
];

#[test]
fn edge_data_runs_give_the_report_of_the_ordered_path() {
    for model in LIVE_MODELS {
        for table in ["--exact", "--fingerprint"] {
            for workers in ["1", "4"] {
                for ram in [false, true] {
                    let mut args = vec!["--workers", workers, table];
                    if !ram {
                        args.extend(["--disable-opt", "ram-levels"]);
                    }
                    let new = run(model, &args, &[]);
                    let name = format!("{model} {table} workers={workers} ram={ram}");
                    if !ram {
                        assert!(
                            !new.events("seen_move").is_empty(),
                            "{name}: not on the files"
                        );
                    }
                    if ram && model.contains("discovery/ring_") {
                        assert!(new.events("seen_move").is_empty(), "{name}: moved");
                    }
                    let mut ordered_args = args.clone();
                    ordered_args.extend(["--disable-opt", "seen-disk"]);
                    let ordered = run(model, &ordered_args, &[]);
                    assert!(ordered.events("seen_move").is_empty(), "{name}");
                    assert_eq!(
                        results(&new, workers == "1"),
                        results(&ordered, workers == "1"),
                        "{name}"
                    );
                }
            }
        }
    }
}

#[test]
fn edge_data_runs_cross_from_memory_to_the_files_with_the_same_report() {
    let wide = ("TALIA_TEST_RAM_WIDE", "1");
    for model in LIVE_MODELS {
        for settings in [vec![wide], vec![SPILL_AT]] {
            let args = ["--workers", "4", "--fingerprint"];
            let new = run(model, &args, &settings);
            let name = format!("{model} {settings:?}");
            let mut ordered_args = args.to_vec();
            ordered_args.extend(["--disable-opt", "seen-disk"]);
            let ordered = run(model, &ordered_args, &[]);
            assert_eq!(results(&new, false), results(&ordered, false), "{name}");
            let rules: Vec<_> = new
                .events("seen_move")
                .iter()
                .map(|event| event["rule"].as_str().unwrap_or("").to_string())
                .collect();
            assert!(
                rules
                    .iter()
                    .all(|rule| ["wide", "spill", "test", "discovery", ""].contains(&rule.as_str())),
                "{name}: {rules:?}"
            );
        }
    }
}

#[test]
fn the_captured_graph_equals_the_ordered_graph() {
    for model in GRAPH_MODELS {
        for table in ["--exact", "--fingerprint"] {
            for workers in ["1", "2", "4", "8"] {
                let mut args = vec!["--workers", workers, table, "--graph"];
                args.extend(["--disable-opt", "ram-levels"]);
                let new = run(model, &args, &[]);
                let name = format!("{model} {table} workers={workers}");
                assert!(
                    !new.events("seen_move").is_empty(),
                    "{name}: not on the worker loop"
                );
                let mut ordered_args = args.clone();
                ordered_args.extend(["--disable-opt", "seen-disk"]);
                let ordered = run(model, &ordered_args, &[]);
                assert!(new.report["graph"].is_object(), "{name}: no graph");
                assert_eq!(
                    super::oid_graph_ids::graph_values(&new.report["graph"]),
                    super::oid_graph_ids::graph_values(&ordered.report["graph"]),
                    "{name}"
                );
                assert_eq!(results(&new, true), results(&ordered, true), "{name}");
            }
        }
    }
}

#[test]
fn the_captured_graph_of_the_levels_in_memory_equals_the_ordered_graph() {
    for model in GRAPH_MODELS {
        for workers in ["1", "4"] {
            let args = ["--workers", workers, "--fingerprint", "--graph"];
            let new = run(model, &args, &[]);
            let name = format!("{model} workers={workers}");
            let mut ordered_args = args.to_vec();
            ordered_args.extend(["--disable-opt", "seen-disk"]);
            let ordered = run(model, &ordered_args, &[]);
            assert!(new.report["graph"].is_object(), "{name}: no graph");
            assert_eq!(
                super::oid_graph_ids::graph_values(&new.report["graph"]),
                super::oid_graph_ids::graph_values(&ordered.report["graph"]),
                "{name}"
            );
            assert_eq!(results(&new, true), results(&ordered, true), "{name}");
        }
    }
}

#[test]
fn a_liveness_ring_stays_in_memory() {
    let ring = "tests/fixtures/discovery/live_ring.tal";
    for table in ["--fingerprint", "--exact"] {
        for workers in ["1", "4"] {
            let args = ["--workers", workers, table, "--scenario", "l2"];
            let new = run(ring, &args, &[]);
            let name = format!("{table} workers={workers}");
            assert!(new.events("seen_move").is_empty(), "{name}: moved");
            let mut ordered_args = args.to_vec();
            ordered_args.extend(["--disable-opt", "seen-disk"]);
            let ordered = run(ring, &ordered_args, &[]);
            assert_eq!(results(&new, true), results(&ordered, true), "{name}");
        }
    }
}

#[test]
fn a_spill_crosses_with_the_lasso_of_the_ordered_path() {
    for model in [
        "tests/fixtures/seen_disk/live_edges.tal",
        "tests/fixtures/discovery/live_ring.tal",
        "tests/fixtures/discovery/ring_sym_fail.tal",
        "tests/fixtures/discovery/ring_view_fail.tal",
        "tests/fixtures/discovery/ring_constraint_fail.tal",
    ] {
        for table in ["--fingerprint", "--exact"] {
            let mut args = vec!["--workers", "1", table];
            if model.ends_with("live_ring.tal") {
                args.extend(["--scenario", "l2"]);
            }
            let new = run(model, &args, &[SPILL_AT]);
            let name = format!("{model} {table}");
            let rules: Vec<_> = new
                .events("seen_move")
                .iter()
                .map(|event| event["rule"].as_str().unwrap_or("").to_string())
                .collect();
            assert_eq!(
                rules.first().map(String::as_str),
                Some("spill"),
                "{name}: {rules:?}"
            );
            let mut ordered_args = args.clone();
            ordered_args.extend(["--disable-opt", "seen-disk"]);
            let ordered = run(model, &ordered_args, &[]);
            assert_eq!(results(&new, true), results(&ordered, true), "{name}");
        }
    }
}
