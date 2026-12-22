use super::*;

const LIVE: &str = "tests/fixtures/seen_disk/live_edges.tal";
const DETERM: &str = "tests/fixtures/live_cov/determ_fair.tal";
const MOVE_AT_20: (&str, &str) = ("TALIA_TEST_SEEN_AT_STATES", "20");
const WIDE_AT_ONE: (&str, &str) = ("TALIA_TEST_RAM_WIDE", "1");

const LIVE_VERDICTS: [&str; 8] = [
    "Holds",
    "Counterexample",
    "Counterexample",
    "Counterexample",
    "Holds",
    "Counterexample",
    "Counterexample",
    "Holds",
];
const DETERM_VERDICTS: [&str; 9] = [
    "Holds",
    "Counterexample",
    "Counterexample",
    "Holds",
    "Counterexample",
    "Holds",
    "Holds",
    "Holds",
    "Holds",
];

fn verdicts(model: &str) -> &'static [&'static str] {
    if model == LIVE {
        &LIVE_VERDICTS
    } else {
        &DETERM_VERDICTS
    }
}

fn ordered<'a>(args: &[&'a str]) -> Vec<&'a str> {
    let mut ordered = args.to_vec();
    ordered.extend(["--disable-opt", "seen-disk"]);
    ordered
}

fn checked(run: Run, model: &str, name: &str) -> Run {
    assert_eq!(actuals(&run), verdicts(model), "{name}: verdicts");
    for job in run.report["jobs"].as_array().unwrap() {
        assert!(job["error"].is_null(), "{name}: {}", job["error"]);
        if job["actual"] != "Counterexample" {
            continue;
        }
        let replay = &job["replay"];
        assert_eq!(
            replay["checked"], true,
            "{name}: {}: {job}",
            job["property"]
        );
        assert!(replay["fault"].is_null(), "{name}: {replay}");
        assert!(replay["not_checked"].is_null(), "{name}: {replay}");
        assert_eq!(replay["path"], true, "{name}: {replay}");
        assert_eq!(replay["property"], true, "{name}: {replay}");
        assert_eq!(replay["fairness"], true, "{name}: {replay}");
    }
    run
}

fn lassos(run: &Run) -> Vec<Value> {
    run.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|job| job["actual"] == "Counterexample")
        .map(|job| serde_json::json!([job["spec"], job["property"], job["trace"]]))
        .collect()
}

fn graph(run: &Run) -> Value {
    assert!(run.report["graph"]["states"].is_array(), "no --graph");
    run.report["graph"].clone()
}

fn assert_same_output(found: &Run, base: &Run, name: &str) {
    assert_eq!(graph(found), graph(base), "{name}: state IDs");
    assert_eq!(lassos(found), lassos(base), "{name}: lasso");
    assert_eq!(found.code, base.code, "{name}: exit code");
    assert_eq!(results(found, true), results(base, true), "{name}");
}

struct Phase {
    name: &'static str,
    args: &'static [&'static str],
    settings: &'static [(&'static str, &'static str)],
    rule: fn(workers: &str) -> Option<&'static str>,
}

const PHASES: [Phase; 4] = [
    Phase {
        name: "memory",
        args: &[],
        settings: &[],
        rule: |_| None,
    },
    Phase {
        name: "spill",
        args: &[],
        settings: &[SPILL_AT, MOVE_AT_20],
        rule: |_| Some("spill"),
    },
    Phase {
        name: "files",
        args: &["--disable-opt", "ram-levels"],
        settings: &[],
        rule: |_| Some("discovery"),
    },
    Phase {
        name: "wide",
        args: &["--disable-opt", "deterministic-at-once"],
        settings: &[WIDE_AT_ONE],
        rule: |workers| (workers != "1").then_some("wide"),
    },
];

fn assert_phase(run: &Run, phase: &Phase, workers: &str, name: &str) {
    let rules: Vec<_> = run
        .events("seen_move")
        .iter()
        .map(|event| event["rule"].as_str().unwrap_or("").to_string())
        .collect();
    match (phase.rule)(workers) {
        None => assert!(rules.is_empty(), "{name}: moved: {rules:?}"),
        Some(rule) => {
            assert!(!rules.is_empty(), "{name}: no seen_move");
            assert!(
                rules.iter().all(|found| found == rule),
                "{name}: rules {rules:?}, wanted {rule}"
            );
        }
    }
}

fn deterministic(
    model: &str,
    phase: &Phase,
    table: &str,
    workers: &str,
    extra: &[&str],
    name: &str,
) -> Run {
    let mut args = vec!["--deterministic", "--graph", table, "--workers", workers];
    args.extend_from_slice(phase.args);
    args.extend_from_slice(extra);
    let run = checked(run(model, &args, phase.settings), model, name);
    assert_phase(&run, phase, workers, name);
    run
}

#[test]
fn deterministic_liveness_numbers_and_lassos_do_not_depend_on_the_worker_count() {
    for model in [LIVE, DETERM] {
        for table in ["--fingerprint", "--exact"] {
            let base_name = format!("{model} {table} memory 1");
            let base = deterministic(model, &PHASES[0], table, "1", &[], &base_name);
            let (base_graph, base_lassos) = (graph(&base), lassos(&base));
            assert_eq!(
                base_lassos.len(),
                verdicts(model)
                    .iter()
                    .filter(|v| **v == "Counterexample")
                    .count()
            );
            for phase in &PHASES {
                let other_command = phase.args.contains(&"--disable-opt");
                let own_name = format!("{model} {table} {} 1", phase.name);
                let own = deterministic(model, phase, table, "1", &[], &own_name);
                if other_command {
                    assert_eq!(results(&own, false), results(&base, false), "{own_name}");
                }
                for workers in ["1", "2", "4", "8"] {
                    let name = format!("{model} {table} {} {workers}", phase.name);
                    let found = deterministic(model, phase, table, workers, &[], &name);
                    assert_same_output(&found, &own, &name);
                    if !other_command {
                        assert_eq!(graph(&found), base_graph, "{name}: state IDs");
                        assert_eq!(lassos(&found), base_lassos, "{name}: lasso");
                        assert_same_output(&found, &base, &name);
                    }
                }
                let again = deterministic(model, phase, table, "4", &[], &own_name);
                let first = deterministic(model, phase, table, "4", &[], &own_name);
                assert_same_output(
                    &again,
                    &first,
                    &format!("{model} {table} {} repeated", phase.name),
                );
            }
        }
    }
}

#[test]
fn tlc_parity_liveness_gives_the_ordered_report_at_any_worker_count() {
    for model in [LIVE, DETERM] {
        let base = ["--tlc-parity", "--fingerprint", "--workers", "1"];
        let name = format!("{model} ordered");
        let ram = checked(run(model, &ordered(&base), &[]), model, &name);
        for workers in ["1", "4", "8"] {
            let args = ["--tlc-parity", "--fingerprint", "--workers", workers];
            let name = format!("{model} tlc-parity {workers}");
            let disk = checked(run(model, &args, &[SPILL_AT, MOVE_AT_20]), model, &name);
            assert!(!disk.events("seen_move").is_empty(), "{name}: no seen_move");
            assert_eq!(results(&disk, false), results(&ram, false), "{name}");
            let one = checked(
                run(
                    model,
                    &["--tlc-parity", "--fingerprint", "--workers", "1"],
                    &[SPILL_AT, MOVE_AT_20],
                ),
                model,
                &name,
            );
            assert_eq!(
                results(&disk, true),
                results(&one, true),
                "{name}: same command"
            );
        }
    }
}

#[test]
fn a_switch_changes_no_result_of_a_liveness_run_that_moves() {
    for model in [LIVE, DETERM] {
        let one = ["--fingerprint", "--workers", "1"];
        let name = format!("{model} ordered");
        let ram = checked(run(model, &ordered(&one), &[]), model, &name);
        let plain = checked(
            run(model, &one, &[SPILL_AT, MOVE_AT_20]),
            model,
            &format!("{model} plain"),
        );
        assert!(
            !plain.events("seen_move").is_empty(),
            "{model}: no seen_move"
        );
        assert_eq!(results(&plain, false), results(&ram, false), "{model}");
        for switch in ["direct-io", "level-disk", "ram-levels"] {
            let name = format!("{model} --disable-opt {switch}");
            let mut args = one.to_vec();
            args.extend(["--disable-opt", switch]);
            let off = checked(run(model, &args, &[SPILL_AT, MOVE_AT_20]), model, &name);
            assert_eq!(off.code, ram.code, "{name}");
            assert_eq!(results(&off, false), results(&ram, false), "{name}");
            let mut args = vec!["--fingerprint", "--workers", "4", "--disable-opt", switch];
            let four = checked(
                run(model, &args, &[SPILL_AT, MOVE_AT_20]),
                model,
                &format!("{name} 4 workers"),
            );
            assert_eq!(
                results(&four, false),
                results(&ram, false),
                "{name} 4 workers"
            );
            if switch == "level-disk" {
                continue;
            }
            args.extend(["--deterministic", "--graph"]);
            let without = [
                "--fingerprint",
                "--workers",
                "4",
                "--deterministic",
                "--graph",
            ];
            let reference = checked(
                run(model, &without, &[SPILL_AT, MOVE_AT_20]),
                model,
                &format!("{model} deterministic"),
            );
            let mut own: Option<Run> = None;
            for workers in ["1", "4", "8"] {
                let mut with_args = args.clone();
                let at = with_args.iter().position(|a| *a == "--workers").unwrap();
                with_args[at + 1] = workers;
                let with = checked(
                    run(model, &with_args, &[SPILL_AT, MOVE_AT_20]),
                    model,
                    &format!("{name} deterministic {workers}"),
                );
                assert_eq!(
                    results(&with, false),
                    results(&reference, false),
                    "{name} {workers}"
                );
                match &own {
                    None => own = Some(with),
                    Some(first) => assert_same_output(&with, first, &format!("{name} {workers}")),
                }
            }
        }
    }
}

#[test]
fn the_switches_change_no_result_without_the_move_and_in_exact_mode() {
    for model in [LIVE, DETERM] {
        let base = ["--deterministic", "--graph", "--workers", "8"];
        let reference = checked(run(model, &base, &[]), model, &format!("{model} 8"));
        for switch in ["direct-io", "ram-levels"] {
            for table in ["--fingerprint", "--exact"] {
                let name = format!("{model} {table} --disable-opt {switch}");
                let mut args = base.to_vec();
                args.extend([table, "--disable-opt", switch]);
                let off = checked(run(model, &args, &[]), model, &name);
                assert_eq!(results(&off, false), results(&reference, false), "{name}");
                for workers in ["1", "2", "4"] {
                    let mut again = args.clone();
                    again[3] = workers;
                    let found =
                        checked(run(model, &again, &[]), model, &format!("{name} {workers}"));
                    assert_same_output(&found, &off, &format!("{name} {workers}"));
                }
            }
        }
    }
}

#[test]
fn disabling_level_disk_gives_the_same_answers_and_its_own_numbering() {
    for model in [LIVE, DETERM] {
        let base = [
            "--deterministic",
            "--graph",
            "--fingerprint",
            "--workers",
            "4",
        ];
        let reference = checked(run(model, &base, &[]), model, &format!("{model} default"));
        let mut own: Option<Run> = None;
        for workers in ["1", "2", "4", "8", "4"] {
            let args = [
                "--deterministic",
                "--graph",
                "--fingerprint",
                "--workers",
                workers,
                "--disable-opt",
                "level-disk",
            ];
            let name = format!("{model} level-disk off, {workers} workers");
            let off = checked(run(model, &args, &[]), model, &name);
            assert_eq!(
                results(&off, false),
                results(&reference, false),
                "{name}: answers"
            );
            match &own {
                None => own = Some(off),
                Some(first) => assert_same_output(&off, first, &name),
            }
        }
    }
}

#[test]
fn a_refused_direct_io_changes_no_result_of_a_liveness_run_that_moves() {
    let refuse = ("TALIA_TEST_REFUSE_DIRECT_IO", "1");
    for model in [LIVE, DETERM] {
        let mut first_off: Option<(Value, Vec<Value>, Value)> = None;
        for workers in ["1", "4"] {
            let args = [
                "--deterministic",
                "--graph",
                "--fingerprint",
                "--direct-io",
                "--workers",
                workers,
            ];
            let name = format!("{model} {workers}");
            let plain = checked(run(model, &args, &[SPILL_AT, MOVE_AT_20]), model, &name);
            assert!(
                !plain.events("seen_move").is_empty(),
                "{name}: no seen_move"
            );
            let refused = checked(
                run(model, &args, &[SPILL_AT, MOVE_AT_20, refuse]),
                model,
                &format!("{name} refused"),
            );
            assert!(
                !refused.events("seen_move").is_empty(),
                "{name}: refused, no move"
            );
            let opens = refused.events("direct_io");
            if cfg!(target_os = "linux") {
                assert!(
                    !opens.is_empty(),
                    "{name}: no file was opened for direct I/O"
                );
            } else {
                assert!(
                    opens.is_empty(),
                    "{name}: direct I/O event on a system without direct I/O"
                );
            }
            assert!(
                opens.iter().all(|event| event["direct"] == false),
                "{name}: a file was opened direct against the refusal"
            );
            assert_eq!(graph(&refused), graph(&plain), "{name}: state IDs");
            assert_eq!(results(&refused, true), results(&plain, true), "{name}");
            let mut off_args = args.to_vec();
            off_args.extend(["--disable-opt", "direct-io"]);
            let off = checked(
                run(model, &off_args, &[SPILL_AT, MOVE_AT_20, refuse]),
                model,
                &format!("{name} switch and refusal"),
            );
            assert!(
                off.events("direct_io")
                    .iter()
                    .all(|event| event["direct"] == false),
                "{name}: a file was opened direct with the switch"
            );
            assert_eq!(
                results(&off, false),
                results(&plain, false),
                "{name}: answers"
            );
            let own = (graph(&off), lassos(&off), results(&off, true));
            match &first_off {
                None => first_off = Some(own),
                Some(first) => assert_eq!(&own, first, "{name}: the switched command, its output"),
            }
        }
    }
}

#[test]
fn without_a_spill_folder_a_liveness_run_stays_in_memory() {
    let blocked = ("XDG_CACHE_HOME", "/dev/null/none");
    for model in [LIVE, DETERM] {
        for workers in ["1", "4", "8"] {
            for flag in ["--deterministic", "--fingerprint"] {
                let mut args = vec!["--graph", "--workers", workers, flag];
                if flag == "--deterministic" {
                    args.push("--fingerprint");
                }
                let name = format!("{model} {flag} {workers}");
                let free = checked(run(model, &args, &[]), model, &format!("{name} free"));
                let forced: [&[(&str, &str)]; 3] =
                    [&[], &[WIDE_AT_ONE], &[MOVE_AT_20, WIDE_AT_ONE]];
                for settings in forced {
                    let mut settings = settings.to_vec();
                    settings.push(blocked);
                    let no_folder = checked(
                        run(model, &args, &settings),
                        model,
                        &format!("{name} {settings:?}"),
                    );
                    assert!(
                        no_folder.events("seen_move").is_empty(),
                        "{name} {settings:?}: moved with no folder"
                    );
                    if flag == "--deterministic" {
                        assert_eq!(
                            graph(&no_folder),
                            graph(&free),
                            "{name} {settings:?}: state IDs"
                        );
                    } else {
                        assert_eq!(
                            super::oid_graph_ids::graph_values(&graph(&no_folder)),
                            super::oid_graph_ids::graph_values(&graph(&free)),
                            "{name} {settings:?}: the graph by value"
                        );
                    }
                    if flag == "--deterministic" || workers == "1" {
                        assert_eq!(
                            results(&no_folder, true),
                            results(&free, true),
                            "{name} {settings:?}"
                        );
                    } else {
                        assert_eq!(
                            results(&no_folder, false),
                            results(&free, false),
                            "{name} {settings:?}"
                        );
                    }
                }
                if workers == "1" && flag == "--fingerprint" {
                    let ram = checked(
                        run(model, &ordered(&args), &[blocked]),
                        model,
                        &format!("{name} ordered"),
                    );
                    assert_eq!(
                        results(&free, false),
                        results(&ram, false),
                        "{name} ordered"
                    );
                }
            }
        }
    }
}

fn filter_run(
    model: &str,
    extra: &[&str],
    settings: &[(&str, &str)],
) -> (Option<i32>, String, String, bool) {
    let folder = Folder::new();
    let log = folder.0.join("engine.jsonl");
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args([
            "check",
            model,
            "--engine",
            "native",
            "--json",
            "--workers",
            "2",
        ])
        .args(["--memory-limit", "4096", "--seen-filter-entries", "1000"])
        .arg("--engine-log")
        .arg(&log)
        .args(extra)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("XDG_CACHE_HOME", &folder.0)
        .env_remove("TALIA_NATIVE_DIAG");
    for setting in SETTINGS {
        command.env_remove(setting);
    }
    command.envs(settings.iter().copied());
    let output = command.output().unwrap();
    let searched = std::fs::read_to_string(&log)
        .unwrap_or_default()
        .lines()
        .any(|line| line.contains("\"event\":\"initial\"") || line.contains("\"event\":\"level\""));
    (
        output.status.code(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
        searched,
    )
}

const FILTER_MESSAGE: &str =
    "--seen-filter-entries applies only to a search that keeps no edges of the graph";

#[test]
fn the_seen_filter_is_refused_before_a_liveness_run_that_would_move() {
    for model in [LIVE, DETERM] {
        let (code, stdout, stderr, searched) = filter_run(model, &[], &[SPILL_AT, MOVE_AT_20]);
        assert!(!searched, "{model}: the search began: {stdout}");
        assert_eq!(code, Some(2), "{model}: {stderr}");
        assert!(stderr.contains(FILTER_MESSAGE), "{model}: {stderr}");
        assert!(
            stdout.trim().is_empty(),
            "{model}: a report was printed: {stdout}"
        );
    }
}

#[test]
fn the_seen_filter_is_refused_before_a_liveness_run_that_does_not_move() {
    let (code, stdout, stderr, searched) = filter_run(DETERM, &[], &[]);
    assert!(!searched && code == Some(2), "{code:?}: {stdout}{stderr}");
    assert!(stderr.contains(FILTER_MESSAGE), "{stderr}");
    let selected = ["--property", "y_full"];
    let (code, stdout, stderr, searched) = filter_run(DETERM, &selected, &[]);
    assert!(!searched && code == Some(2), "{code:?}: {stdout}{stderr}");
    assert!(stderr.contains(FILTER_MESSAGE), "{stderr}");
}

#[test]
fn the_seen_filter_still_runs_a_safety_model_that_moves() {
    let (code, stdout, stderr, searched) =
        filter_run(RING, &["--fingerprint"], &[SPILL_AT, CHUNK, SEEN_AT]);
    assert!(searched, "{stderr}");
    assert_ne!(code, Some(2), "{stderr}");
    let report: Value = serde_json::from_str(&stdout).unwrap();
    for job in report["jobs"].as_array().unwrap() {
        assert_ne!(job["actual"], "ToolError", "{job}");
    }
}

const BUDGET: &str = "tests/fixtures/live_cov/budget_grid.tal";
const NO_CROSS_CHECK: (&str, &str) = ("TALIA_TEST_NO_CROSS_CHECK", "1");
const SWITCH: [&str; 2] = ["--disable-opt", "edge-ids-at-once"];

fn peak_resident(run: &Run) -> u64 {
    run.events("memory")
        .iter()
        .filter_map(|event| event["resident"].as_u64())
        .max()
        .unwrap()
}

#[test]
fn the_memory_budget_starts_the_spill_and_the_move_of_a_liveness_run() {
    let scenario = ["--scenario", "big", "--fingerprint"];
    let with = |workers: &'static str, extra: &[&'static str]| {
        let mut args = vec!["--workers", workers];
        args.extend_from_slice(&scenario);
        args.extend_from_slice(extra);
        args
    };
    let name = "budget_grid big";
    let verdicts = ["Holds", "Counterexample", "Holds"];
    let check = |run: Run, name: &str| -> Run {
        assert_eq!(
            &actuals(&run)[..3],
            verdicts,
            "{name}: verdicts {}",
            run.report
        );
        for job in run.report["jobs"].as_array().unwrap() {
            assert!(job["error"].is_null(), "{name}: {}", job["error"]);
            if job["actual"] == "Counterexample" {
                let replay = &job["replay"];
                assert_eq!(replay["checked"], true, "{name}: {replay}");
                assert!(replay["fault"].is_null(), "{name}: {replay}");
                assert!(replay["not_checked"].is_null(), "{name}: {replay}");
                assert_eq!(replay["path"], true, "{name}: {replay}");
                assert_eq!(replay["property"], true, "{name}: {replay}");
                assert_eq!(replay["fairness"], true, "{name}: {replay}");
            }
        }
        run
    };
    let ram = check(
        run(BUDGET, &ordered(&with("1", &[])), &[NO_CROSS_CHECK]),
        "ordered",
    );
    assert!(ram.events("seen_move").is_empty());
    let deterministic_reference = check(
        run(BUDGET, &with("1", &["--deterministic"]), &[NO_CROSS_CHECK]),
        "deterministic reference",
    );
    let arms: [(&str, &[&'static str], &str); 4] = [
        ("at once (default)", &[], "at once"),
        ("sorted (switch)", &SWITCH, "sorted"),
        ("--deterministic", &["--deterministic"], "at once"),
        (
            "--deterministic, sorted (switch)",
            &["--deterministic", "--disable-opt", "deterministic-at-once"],
            "sorted",
        ),
    ];
    for (arm, extra, route) in arms {
        for workers in ["1", "4", "8"] {
            let calibration = check(run(BUDGET, &with(workers, extra), &[NO_CROSS_CHECK]), arm);
            assert!(
                calibration.events("spill").is_empty(),
                "{name} {arm}: the calibration spilled"
            );
            assert!(
                calibration.events("seen_move").is_empty(),
                "{name} {arm}: the calibration moved"
            );
            let peak = peak_resident(&calibration);
            assert!(peak > 0);
            let factor = if cfg!(target_os = "macos") { 2.0 } else { 1.25 };
            let limit_mb = (peak as f64 * factor / (1024.0 * 1024.0)).ceil() as u64;
            let limit: &str = Box::leak(limit_mb.to_string().into_boxed_str());
            let mut settings = vec![("--memory-limit", limit), NO_CROSS_CHECK];
            if cfg!(target_os = "macos") {
                settings.push(("--eviction-threshold", "0.40"));
            }
            let name = format!("{name} {arm}, {workers} workers, limit {limit} MB (peak {peak} B)");
            let disk = check(
                run_within(
                    BUDGET,
                    &with(workers, extra),
                    &settings,
                    Duration::from_secs(300),
                ),
                &name,
            );
            let routes = disk.events("search_route");
            assert!(!routes.is_empty(), "{name}: no search_route");
            for event in routes {
                assert_eq!(event["route"], "worker", "{name}: {event}");
                assert_eq!(event["edge_targets"], route, "{name}: {event}");
            }
            let spills = disk.events("spill");
            assert!(!spills.is_empty(), "{name}: the budget started no spill");
            let moves = disk.events("seen_move");
            assert!(!moves.is_empty(), "{name}: the budget started no move");
            assert!(
                moves.iter().all(|event| event["rule"] == "spill"),
                "{name}: the move was not the one of the spill: {moves:?}"
            );
            assert!(
                spills[0]["t_ms"].as_f64() <= moves[0]["t_ms"].as_f64(),
                "{name}"
            );
            assert!(disk.confirmed("candidates") > 0, "{name}: no candidate");
            assert_eq!(disk.code, ram.code, "{name}");
            if extra == ["--deterministic"] {
                assert!(
                    disk.events("level_move").is_empty(),
                    "{name}: a move inside a level"
                );
            }
            if extra.contains(&"--deterministic") {
                assert_eq!(lassos(&disk), lassos(&deterministic_reference), "{name}");
                assert_eq!(
                    results(&disk, true),
                    results(&deterministic_reference, true),
                    "{name}"
                );
            } else {
                assert_eq!(
                    results(&disk, workers == "1"),
                    results(&ram, workers == "1"),
                    "{name}"
                );
            }
            assert!(
                peak_resident(&disk) <= limit_mb * 1024 * 1024,
                "{name}: resident {} B over the limit",
                peak_resident(&disk)
            );
        }
    }
}

#[test]
fn the_seen_filter_is_refused_before_a_graph_run_and_before_a_view_run_that_would_move() {
    let (code, stdout, stderr, searched) =
        filter_run(RING, &["--graph"], &[SPILL_AT, CHUNK, SEEN_AT]);
    assert!(!searched, "--graph: the search began: {stdout}");
    assert_eq!(code, Some(2), "--graph: {stderr}");
    assert!(
        stderr.contains(FILTER_MESSAGE) && stderr.contains("--graph"),
        "{stderr}"
    );
    assert!(
        stdout.trim().is_empty(),
        "--graph: a report was printed: {stdout}"
    );
    let view = "tests/fixtures/constraints/view.tal";
    let args = ["--property", "below_five", "--unverified-view"];
    let two = [
        ("TALIA_TEST_SPILL_AT_STATES", "2"),
        ("TALIA_TEST_SEEN_AT_STATES", "2"),
    ];
    let (code, stdout, stderr, searched) = filter_run(view, &args, &two);
    assert!(!searched, "view: the search began: {stdout}");
    assert_eq!(code, Some(2), "view: {stderr}");
    assert!(
        stderr.contains(FILTER_MESSAGE) && stderr.contains("not proved safe"),
        "{stderr}"
    );
    assert!(
        stdout.trim().is_empty(),
        "view: a report was printed: {stdout}"
    );
}
