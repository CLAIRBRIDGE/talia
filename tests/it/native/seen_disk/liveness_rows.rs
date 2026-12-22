use super::*;

fn ordered<'a>(args: &[&'a str]) -> Vec<&'a str> {
    let mut ordered = args.to_vec();
    ordered.extend(["--disable-opt", "seen-disk"]);
    ordered
}

fn checked(run: Run) -> Run {
    for job in run.report["jobs"].as_array().unwrap() {
        assert_ne!(
            job["actual"], "ToolError",
            "{}: {}",
            job["property"], job["error"]
        );
    }
    run
}

const VIEW: &str = "tests/fixtures/seen_disk/live_view.tal";
const REFINE: &str = "tests/fixtures/seen_disk/live_refine/model.tal";
const FAULTS: &str = "tests/fixtures/seen_disk/live_faults.tal";
const LIVE: &str = "tests/fixtures/seen_disk/live_edges.tal";

fn same_as_ram(model: &str, args: &[&str], at: &str) -> Run {
    same_as_ram_spilling(model, args, ("60", at))
}

fn same_as_ram_spilling(model: &str, args: &[&str], (spill, at): (&str, &str)) -> Run {
    let ram = checked(run(model, &ordered(args), &[]));
    assert!(
        ram.events("seen_move").is_empty(),
        "{model} {args:?}: RAM run moved"
    );
    let disk = checked(run(
        model,
        args,
        &[
            ("TALIA_TEST_SPILL_AT_STATES", spill),
            ("TALIA_TEST_SEEN_AT_STATES", at),
        ],
    ));
    let name = format!("{model} {args:?}");
    assert!(!disk.events("seen_move").is_empty(), "{name}: no seen_move");
    assert_eq!(disk.code, ram.code, "{name}");
    assert_eq!(results(&disk, true), results(&ram, true), "{name}");
    disk
}

#[test]
fn a_view_run_moves_with_the_report_of_ram() {
    for scenario in ["view_unfair", "view_fair"] {
        same_as_ram_spilling(
            VIEW,
            &["--scenario", scenario, "--workers", "1", "--fingerprint"],
            ("4", "8"),
        );
    }
}

#[test]
fn a_graph_output_run_moves_with_the_graph_of_ram() {
    for scenario in ["unfair", "fair_steps"] {
        let disk = same_as_ram(
            LIVE,
            &[
                "--scenario",
                scenario,
                "--workers",
                "1",
                "--fingerprint",
                "--graph",
            ],
            "20",
        );
        assert!(
            disk.report
                .get("graph")
                .is_some_and(|graph| !graph.is_null())
        );
    }
}

#[test]
fn a_refinement_with_fairness_moves_with_the_report_of_ram() {
    for scenario in ["unfair", "fair_ab"] {
        let disk = same_as_ram(
            REFINE,
            &["--scenario", scenario, "--workers", "1", "--fingerprint"],
            "20",
        );
        if scenario == "fair_ab" {
            let jobs = disk.report["jobs"].as_array().unwrap();
            assert!(jobs.iter().any(|job| job["property"] == "target.fairness"));
        }
    }
}

#[test]
fn a_fault_heavy_level_moves_and_the_fault_list_is_measured() {
    let args = ["--workers", "1", "--fingerprint"];
    let disk = same_as_ram(FAULTS, &args, "500");
    let events = disk.events("edge_faults");
    assert!(!events.is_empty(), "no edge_faults event");
    let peak = events
        .iter()
        .map(|event| event["peak"].as_u64().unwrap())
        .max()
        .unwrap();
    let bytes = events
        .iter()
        .map(|event| event["bytes"].as_u64().unwrap())
        .max()
        .unwrap();
    println!("fault list: peak {peak} entries, at most {bytes} bytes held at a level end");
    assert_eq!(peak, 0, "no entry for a failed step into a stopped state");
}

#[test]
fn the_rows_of_a_kept_row_run_are_on_disk_with_the_report_of_ram() {
    let args = [
        "--scenario",
        "fair_steps",
        "--workers",
        "1",
        "--fingerprint",
        "--deterministic",
    ];
    let disk = same_as_ram(LIVE, &args, "20");
    let rows = disk.events("edge_rows");
    assert_eq!(rows.len(), 1, "one edge_rows event for the graph");
    assert_eq!(rows[0]["edges"], 578, "409 edges and 169 stutters");
    assert!(rows[0]["disk_bytes"].as_u64().unwrap() > 0);
    let memory = disk.events("memory");
    let last = memory.last().expect("a memory event");
    for part in ["edges", "edge_heap"] {
        assert_eq!(
            last[part].as_u64().unwrap_or(0),
            0,
            "{part} of the graph in RAM"
        );
    }
    assert!(
        last["adjacency"].as_u64().unwrap_or(0) < 1024,
        "adjacency in RAM"
    );
}

const REFINE_CE: &str = "tests/fixtures/seen_disk/live_refine_ce/model.tal";

#[test]
fn a_refinement_fairness_counterexample_moves_with_the_lasso_of_ram() {
    for (scenario, verdict) in [("unfair", "Counterexample"), ("fair_raise", "Holds")] {
        let disk = same_as_ram_spilling(
            REFINE_CE,
            &["--scenario", scenario, "--workers", "1", "--fingerprint"],
            ("4", "8"),
        );
        let job = disk.report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == "target.fairness")
            .expect("the refinement fairness job");
        assert_eq!(job["actual"], verdict, "{scenario}");
        if verdict == "Counterexample" {
            assert!(!job["trace"]["steps"].as_array().unwrap().is_empty());
        }
    }
}

const SYMMETRIC: &str = "tests/fixtures/symmetry/temporal-fairness.tal";

#[test]
fn a_symmetric_liveness_run_moves_with_the_lasso_of_ram() {
    for scenario in ["quotient_weak", "quotient_strong"] {
        let disk = same_as_ram_spilling(
            SYMMETRIC,
            &["--scenario", scenario, "--workers", "1", "--fingerprint"],
            ("2", "4"),
        );
        assert!(
            !disk.events("symmetry").is_empty(),
            "{scenario}: no quotient"
        );
        let job = disk.report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == "impossible")
            .expect("the job impossible");
        assert_eq!(job["actual"], "Counterexample", "{scenario}");
        assert_eq!(
            job["trace"]["steps"].as_array().unwrap().len(),
            8,
            "{scenario}"
        );
    }
}

#[test]
fn a_view_lasso_with_rows_on_disk_equals_the_ordered_report() {
    let model = "tests/fixtures/view-safety/gaps/fair_on_written.tal";
    let args = ["--workers", "1", "--exact"];
    let worker = checked(run(model, &args, &[]));
    let ordered = checked(run(model, &ordered(&args), &[]));
    let job = worker.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "x_settles_moving")
        .expect("the temporal job");
    assert_eq!(job["actual"], "Counterexample");
    assert_eq!(results(&worker, true), results(&ordered, true));
}

#[test]
fn a_view_that_is_unsafe_for_a_fair_action_is_proved_unsafe_with_rows_on_disk() {
    let model = "tests/self/view/fair_enabled.tal";
    for flags in [&["--tlc-parity"][..], &[][..]] {
        let mut args = vec!["--workers", "1", "--exact"];
        args.extend_from_slice(flags);
        let worker = run(model, &args, &[]);
        let ordered = run(model, &ordered(&args), &[]);
        for run in [&worker, &ordered] {
            for job in run.report["jobs"].as_array().unwrap() {
                if job["spec"] == "with_view" {
                    assert_eq!(job["view"]["state"], "proved_unsafe", "{flags:?}: {job}");
                    assert_eq!(job["actual"], "ToolError", "{flags:?}");
                }
            }
        }
        assert_eq!(results(&worker, true), results(&ordered, true), "{flags:?}");
    }
}
