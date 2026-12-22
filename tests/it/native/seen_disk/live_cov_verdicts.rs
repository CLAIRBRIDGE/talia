use super::*;

const FIXTURES: &str = "tests/fixtures/live_cov";
const FORCE_MOVE: [(&str, &str); 2] = [
    ("TALIA_TEST_SPILL_AT_STATES", "10"),
    ("TALIA_TEST_SEEN_AT_STATES", "20"),
];
const WORKERS: [&str; 3] = ["1", "4", "8"];
const FP: &str = "--fingerprint";

const KNOWN_PARTIAL: [(&str, &str); 0] = [];

fn model(file: &str) -> String {
    format!("{FIXTURES}/{file}")
}

fn ordered<'a>(args: &[&'a str]) -> Vec<&'a str> {
    let mut ordered = args.to_vec();
    ordered.extend(["--disable-opt", "seen-disk"]);
    ordered
}

fn jobs(run: &Run) -> &Vec<Value> {
    run.report["jobs"].as_array().unwrap()
}

fn name(job: &Value) -> String {
    format!(
        "{} / {} / {}",
        job["spec"], job["scenario"], job["property"]
    )
}

fn routes(run: &Run) -> Vec<String> {
    run.events("search_route")
        .iter()
        .map(|event| event["route"].as_str().unwrap().to_string())
        .collect()
}

fn checked(run: Run, what: &str) -> Run {
    assert!(!jobs(&run).is_empty(), "{what}: no job");
    for job in jobs(&run) {
        assert_ne!(
            job["actual"],
            "ToolError",
            "{what}: {}: {}",
            name(job),
            job["error"]
        );
    }
    run
}

fn verdicts(run: &Run) -> Value {
    let mut value = results(run, false);
    for job in value["jobs"].as_array_mut().unwrap() {
        job.as_object_mut().unwrap().remove("replay");
    }
    value
}

fn assert_replays(run: &Run, what: &str) -> Vec<(String, String)> {
    let mut partial = Vec::new();
    for job in jobs(run) {
        if job["actual"] != "Counterexample" {
            continue;
        }
        let mark = &job["replay"];
        assert!(mark.is_object(), "{what}: {}: no replay mark", name(job));
        assert!(
            mark.get("fault").is_none(),
            "{what}: {}: {}",
            name(job),
            mark
        );
        if let Some(reason) = mark["not_checked"].as_str() {
            let known = KNOWN_PARTIAL
                .iter()
                .any(|(_, start)| reason.starts_with(start));
            assert!(known, "{what}: {}: a new partial replay: {mark}", name(job));
            assert_eq!(mark["checked"], false, "{what}: {}", name(job));
            partial.push((name(job), reason.to_string()));
            continue;
        }
        for field in ["checked", "path", "property", "fairness"] {
            assert_eq!(
                mark[field],
                true,
                "{what}: {}: the replay is not full ({field}): {mark}",
                name(job)
            );
        }
    }
    partial
}

struct Found {
    holds: usize,
    counterexamples: usize,
    partial: Vec<(String, String)>,
    searches: usize,
}

fn differ(
    file: &str,
    workers: &[&str],
    mode: &str,
    extra: &[&str],
    settings: &[(&str, &str)],
) -> Found {
    let path = model(file);
    let mut found = None;
    for &count in workers {
        let what = format!("{file}, {count} workers, {mode} {extra:?}");
        let mut args = vec!["--workers", count, mode];
        args.extend_from_slice(extra);
        let base = checked(
            run(&path, &ordered(&args), settings),
            &format!("{what}, ordered"),
        );
        assert!(
            base.events("seen_move").is_empty(),
            "{what}: the baseline moved"
        );
        let base_routes = routes(&base);
        assert!(!base_routes.is_empty(), "{what}: no search_route event");
        assert!(
            base_routes.iter().all(|route| route == "ordered"),
            "{what}: the baseline is not the ordered path: {base_routes:?}"
        );
        let mut forced = settings.to_vec();
        forced.extend_from_slice(&FORCE_MOVE);
        let disk = checked(run(&path, &args, &forced), &what);
        let disk_routes = routes(&disk);
        assert_eq!(
            disk_routes.len(),
            base_routes.len(),
            "{what}: the number of searches"
        );
        assert!(
            disk_routes.iter().all(|route| route == "worker"),
            "{what}: not the worker route: {disk_routes:?}"
        );
        assert_eq!(
            disk.events("seen_move").len(),
            disk_routes.len(),
            "{what}: each search must move"
        );
        assert_eq!(disk.code, base.code, "{what}");
        assert_eq!(verdicts(&disk), verdicts(&base), "{what}");
        let base_partial = assert_replays(&base, &format!("{what}, ordered"));
        let partial = assert_replays(&disk, &what);
        assert_eq!(partial, base_partial, "{what}: partial replays differ");
        if count == "1" {
            assert_eq!(results(&disk, true), results(&base, true), "{what}");
        }
        let actual = actuals(&disk);
        let count_of = |kind: &str| actual.iter().filter(|a| *a == kind).count();
        found = Some(Found {
            holds: count_of("Holds"),
            counterexamples: count_of("Counterexample"),
            partial,
            searches: disk_routes.len(),
        });
    }
    found.unwrap()
}

#[test]
fn fairness_with_computed_arguments_gives_the_report_of_ram_with_full_lassos() {
    let found = differ("fair_args.tal", &WORKERS, FP, &[], &[]);
    assert_eq!(found.searches, 12);
    assert!(found.holds > 40 && found.counterexamples > 40, "vacuous");
    assert!(found.partial.is_empty(), "{:?}", found.partial);
}

#[test]
fn weak_and_strong_fairness_differ_in_the_file_phase() {
    let path = model("fair_args.tal");
    for count in WORKERS {
        let args = ["--workers", count, "--fingerprint", "--property", "g1_set"];
        let mut forced = FORCE_MOVE.to_vec();
        forced.push(("TALIA_TEST_LEVEL_CHUNK", "50"));
        let disk = checked(run(&path, &args, &forced), count);
        let verdict = |spec: &str| {
            jobs(&disk)
                .iter()
                .find(|job| job["spec"] == spec && job["property"] == "g1_set")
                .unwrap_or_else(|| panic!("{spec}: no job"))["actual"]
                .clone()
        };
        assert_eq!(verdict("weak_gate_arg"), "Counterexample", "{count}");
        assert_eq!(verdict("strong_gate_arg"), "Holds", "{count}");
        assert_eq!(verdict("strong_gate_all_on"), "Holds", "{count}");
        assert_eq!(verdict("strong_gate_one_on"), "Holds", "{count}");
        assert_eq!(
            disk.events("seen_move").len(),
            routes(&disk).len(),
            "{count}"
        );
        assert!(routes(&disk).iter().all(|route| route == "worker"));
        assert_replays(&disk, count);
    }
}

#[test]
fn the_move_inside_a_level_keeps_the_fairness_verdicts() {
    let found = differ(
        "fair_args.tal",
        &["1", "4"],
        FP,
        &[],
        &[("TALIA_TEST_LEVEL_CHUNK", "7")],
    );
    assert_eq!(found.searches, 12);
    assert!(found.partial.is_empty());
}

#[test]
fn symmetry_with_liveness_gives_the_report_of_ram_with_full_lassos() {
    for (mode, workers) in [("--fingerprint", &WORKERS[..]), ("--exact", &["4"][..])] {
        let found = differ("sym_procs.tal", workers, mode, &[], &[]);
        assert_eq!(found.searches, 5);
        assert!(found.holds > 8 && found.counterexamples >= 5, "vacuous");
        assert!(found.partial.is_empty(), "{:?}", found.partial);
    }
}

#[test]
fn a_view_with_liveness_gives_the_report_of_ram_and_full_lassos_under_fairness() {
    let found = differ("view_live.tal", &WORKERS, FP, &[], &[]);
    assert_eq!(found.searches, 3);
    assert!(found.counterexamples >= 5 && found.holds >= 4, "vacuous");
    assert!(found.partial.is_empty(), "{:?}", found.partial);
}

#[test]
fn many_scenarios_with_temporal_properties_in_one_run() {
    let found = differ("fair_scenarios.tal", &WORKERS, FP, &[], &[]);
    assert_eq!(found.searches, 12);
    assert!(found.holds > 20 && found.counterexamples == 4, "vacuous");
    assert!(found.partial.is_empty());
}

#[test]
fn refinement_with_fairness_gives_the_report_of_ram() {
    let found = differ("fair_refine.tal", &WORKERS, FP, &[], &[]);
    assert_eq!(found.searches, 3);
    assert!(found.holds > 8 && found.counterexamples >= 3, "vacuous");
    assert!(found.partial.is_empty(), "{:?}", found.partial);
}

#[test]
fn more_than_63_fair_conditions_give_the_report_of_ram() {
    let found = differ("fair_many.tal", &WORKERS, FP, &[], &[]);
    assert_eq!(found.searches, 8);
    assert!(found.holds > 10 && found.counterexamples == 4, "vacuous");
    assert!(found.partial.is_empty());
}

#[test]
fn the_comparison_of_the_prepared_facts_runs_with_the_move() {
    let atoms = [("TALIA_CHECK_LIVENESS_ATOMS", "1")];
    for file in ["fair_args.tal", "fair_many.tal", "fair_scenarios.tal"] {
        let found = differ(file, &["1", "4"], FP, &[], &atoms);
        assert!(found.counterexamples > 0, "{file}: vacuous");
        let path = model(file);
        let mut forced = atoms.to_vec();
        forced.extend_from_slice(&FORCE_MOVE);
        let disk = checked(
            run(&path, &["--workers", "4", "--fingerprint"], &forced),
            file,
        );
        let compared = disk
            .events
            .iter()
            .filter(|event| event["event"] == "liveness_edge_log" && event["from_log"] == true)
            .count();
        assert!(compared > 0, "{file}: the edge log was not compared");
    }
}
