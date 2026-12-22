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

const LIVE: &str = "tests/fixtures/seen_disk/live_edges.tal";
const MOVE_AT: (&str, &str) = ("TALIA_TEST_SEEN_AT_STATES", "20");

fn same_as_ram(scenario: &str, workers: &str, extra: &[&str]) {
    let mut args = vec!["--scenario", scenario, "--workers", workers];
    args.extend_from_slice(extra);
    let ram = checked(run(LIVE, &ordered(&args), &[]));
    assert!(
        ram.events("seen_move").is_empty(),
        "{scenario} {workers}: RAM run moved"
    );
    let disk = checked(run(LIVE, &args, &[SPILL_AT, MOVE_AT]));
    let name = format!("{scenario}, {workers} workers, {extra:?}");
    assert!(!disk.events("seen_move").is_empty(), "{name}: no seen_move");
    assert_eq!(disk.code, ram.code, "{name}");
    assert_eq!(
        results(&disk, workers == "1"),
        results(&ram, workers == "1"),
        "{name}"
    );
}

#[test]
fn liveness_without_fairness_moves_with_the_report_of_ram() {
    for workers in ["1", "4"] {
        same_as_ram("unfair", workers, &["--fingerprint"]);
    }
}

#[test]
fn fairness_moves_with_the_report_of_ram() {
    for workers in ["1", "4"] {
        same_as_ram("fair_steps", workers, &["--fingerprint"]);
    }
}

#[test]
fn the_move_inside_a_level_with_small_chunks_gives_the_report_of_ram() {
    let args = [
        "--scenario",
        "fair_steps",
        "--workers",
        "1",
        "--fingerprint",
    ];
    let ram = checked(run(LIVE, &ordered(&args), &[]));
    let disk = checked(run(
        LIVE,
        &args,
        &[SPILL_AT, MOVE_AT, ("TALIA_TEST_LEVEL_CHUNK", "3")],
    ));
    assert!(!disk.events("seen_move").is_empty());
    assert_eq!(results(&disk, true), results(&ram, true));
}

#[test]
fn exact_mode_liveness_moves_with_the_report_of_ram() {
    same_as_ram("fair_steps", "1", &["--exact"]);
}

#[test]
fn a_small_edge_log_buffer_with_the_move_gives_the_report_of_ram() {
    let args = [
        "--scenario",
        "fair_steps",
        "--workers",
        "1",
        "--fingerprint",
    ];
    let ram = checked(run(LIVE, &ordered(&args), &[]));
    let disk = checked(run(
        LIVE,
        &args,
        &[
            SPILL_AT,
            MOVE_AT,
            ("TALIA_TEST_EDGE_LOG_BUFFER_RECORDS", "8"),
        ],
    ));
    assert!(!disk.events("seen_move").is_empty());
    assert_eq!(results(&disk, true), results(&ram, true));
}

fn published_edges(run: &Run) -> Vec<Value> {
    run.events("liveness_published_edge")
        .iter()
        .map(|event| {
            serde_json::json!([
                event["edge"],
                event["source"],
                event["target"],
                event["flags"],
                event["steps"]
            ])
        })
        .collect()
}

#[test]
fn the_moved_run_publishes_the_edges_of_the_ram_run() {
    for scenario in ["unfair", "fair_steps"] {
        let args = ["--scenario", scenario, "--workers", "1", "--fingerprint"];
        let facts = ("TALIA_TEST_LIVENESS_EDGE_FACTS", "1");
        let ram = checked(run(LIVE, &ordered(&args), &[facts]));
        let disk = checked(run(LIVE, &args, &[facts, SPILL_AT, MOVE_AT]));
        assert!(!disk.events("seen_move").is_empty(), "{scenario}");
        let (ram, disk) = (published_edges(&ram), published_edges(&disk));
        assert_eq!(ram.len(), 578, "{scenario}: 409 edges and 169 stutters");
        assert_eq!(disk, ram, "{scenario}");
    }
}

#[test]
fn runs_that_keep_edge_rows_move_with_the_report_of_ram() {
    for (flag, traces) in [("--deterministic", false), ("--tlc-parity", true)] {
        for scenario in ["unfair", "fair_steps"] {
            let args = [
                "--scenario",
                scenario,
                "--workers",
                "1",
                "--fingerprint",
                flag,
            ];
            let ram = checked(run(LIVE, &ordered(&args), &[]));
            let disk = checked(run(LIVE, &args, &[SPILL_AT, MOVE_AT]));
            let name = format!("{scenario} {flag}");
            assert!(!disk.events("seen_move").is_empty(), "{name}: no seen_move");
            assert_eq!(disk.code, ram.code, "{name}");
            assert_eq!(results(&disk, traces), results(&ram, traces), "{name}");
        }
    }
}

fn edge_sets(run: &Run) -> std::collections::BTreeMap<String, Vec<String>> {
    let graph = &run.report["graph"];
    let values = graph["values"].as_array().unwrap();
    let state = |id: &Value| -> String {
        let at = graph["states"][id.as_u64().unwrap() as usize]
            .as_array()
            .unwrap();
        at.iter()
            .enumerate()
            .map(|(variable, index)| values[variable][index.as_u64().unwrap() as usize].to_string())
            .collect::<Vec<_>>()
            .join(",")
    };
    let mut sets = std::collections::BTreeMap::<String, Vec<String>>::new();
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

#[test]
fn at_four_workers_the_moved_run_has_the_edge_sets_of_the_one_worker_run() {
    for scenario in ["unfair", "fair_steps"] {
        let facts = ("TALIA_TEST_LIVENESS_EDGE_FACTS", "1");
        let one = [
            "--scenario",
            scenario,
            "--workers",
            "1",
            "--fingerprint",
            "--graph",
        ];
        let four = [
            "--scenario",
            scenario,
            "--workers",
            "4",
            "--fingerprint",
            "--graph",
        ];
        let reference = checked(run(LIVE, &ordered(&one), &[facts]));
        let disk = checked(run(LIVE, &four, &[facts, SPILL_AT, MOVE_AT]));
        assert!(
            !disk.events("seen_move").is_empty(),
            "{scenario}: no seen_move"
        );
        let (reference, disk) = (edge_sets(&reference), edge_sets(&disk));
        assert_eq!(reference.len(), disk.len(), "{scenario}: sources");
        assert_eq!(disk, reference, "{scenario}");
    }
}

#[test]
fn the_literals_read_the_spilled_states_in_runs() {
    let args = ["--scenario", "fair_steps", "--workers", "2", "--exact"];
    let run = checked(run(
        LIVE,
        &args,
        &[SPILL_AT, MOVE_AT, ("TALIA_TEST_NO_CROSS_CHECK", "1")],
    ));
    let atoms = run.events("liveness_atoms");
    assert!(!atoms.is_empty(), "no liveness_atoms event");
    assert!(
        atoms.iter().all(|event| event["from_search"] == false),
        "the literals were read from the search: {atoms:?}"
    );
    let states = atoms[0]["states"].as_u64().unwrap();
    let sites = run
        .events("io_sites")
        .last()
        .copied()
        .expect("an io_sites event")["sites"]
        .clone();
    let calls = |site: &str| sites[site]["calls"].as_u64().unwrap();
    let properties = atoms.len() as u64;
    assert!(
        calls("storage_state") < states,
        "the states were read one by one ({} reads, {states} states, {properties} properties): {sites}",
        calls("storage_state")
    );
    assert!(
        calls("columns") <= states / 2 + 8,
        "the column of offsets was read for each state ({} reads, {states} states, {properties} properties): {sites}",
        calls("columns")
    );
}
