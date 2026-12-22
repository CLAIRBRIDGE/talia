use super::*;

const TWO_RULES: &str = "tests/fixtures/discovery/two_rules.tal";
const MODES: [&str; 2] = ["--deterministic", "--tlc-parity"];
const PROBE: (&str, &str) = ("TALIA_TEST_PUBLICATION_ORDER", "1");

fn published(run: &Run) -> Vec<(u64, String, String)> {
    let mut ids: Vec<_> = run
        .events("observed_publication")
        .iter()
        .map(|event| {
            (
                event["id"].as_u64().unwrap(),
                event["fp"].to_string(),
                event["path"].as_str().unwrap().to_string(),
            )
        })
        .collect();
    ids.sort();
    ids
}

fn numbers(run: &Run) -> Vec<(u64, String)> {
    published(run)
        .into_iter()
        .map(|(id, fp, _)| (id, fp))
        .collect()
}

fn assert_same_numbers(left: &[(u64, String)], right: &[(u64, String)], name: &str) {
    if left == right {
        return;
    }
    let by_id = |list: &[(u64, String)]| -> std::collections::BTreeMap<u64, Vec<String>> {
        let mut map = std::collections::BTreeMap::new();
        for (id, fp) in list {
            map.entry(*id).or_insert_with(Vec::new).push(fp.clone());
        }
        map
    };
    let (a, b) = (by_id(left), by_id(right));
    let differ: Vec<_> = a
        .keys()
        .chain(b.keys())
        .filter(|id| a.get(id) != b.get(id))
        .take(6)
        .collect();
    panic!(
        "{name}: numbers differ: {} against {} entries; first IDs {differ:?}; ID {:?}: {:?} against {:?}",
        left.len(),
        right.len(),
        differ.first(),
        differ.first().and_then(|id| a.get(id)),
        differ.first().and_then(|id| b.get(id)),
    );
}

fn model_args(model: &str) -> Vec<&'static str> {
    if model == GRID {
        vec!["--property", "corner", "--property", "bounded"]
    } else {
        Vec::new()
    }
}

fn assert_discovery_route(run: &Run, name: &str) {
    let moves = run.events("seen_move");
    let initial = run.events("initial");
    assert!(!moves.is_empty(), "{name}: no move");
    assert_eq!(
        moves.len(),
        initial.len(),
        "{name}: one move for each search"
    );
    for (movement, start) in moves.iter().zip(&initial) {
        assert_eq!(movement["rule"], "discovery", "{name}");
        assert_eq!(movement["early"], true, "{name}");
        assert_eq!(movement["states"], start["states"], "{name}");
    }
    assert!(
        published(run).iter().all(|(_, _, path)| path == "confirm"),
        "{name}: a state was published outside the pass"
    );
}

#[test]
fn numbers_and_traces_do_not_depend_on_the_worker_count() {
    for mode in MODES {
        for table in ["--fingerprint", "--exact"] {
            for model in [GRID, REVISIT, RING, WIDE] {
                let mut args = vec!["--workers", "1", mode, table, "--disable-opt", "ram-levels"];
                args.extend(model_args(model));
                let one = run(model, &args, &[PROBE]);
                let name = format!("{model} {mode} {table}");
                assert_discovery_route(&one, &name);
                assert!(!numbers(&one).is_empty(), "{name}: no states published");
                for workers in ["2", "4", "8", "8"] {
                    args[1] = workers;
                    let many = run(model, &args, &[PROBE]);
                    assert_discovery_route(&many, &name);
                    assert_same_numbers(
                        &numbers(&many),
                        &numbers(&one),
                        &format!("{name}: workers={workers}"),
                    );
                    assert_eq!(
                        results(&many, true),
                        results(&one, true),
                        "{name}: workers={workers}"
                    );
                }
            }
        }
    }
}

#[test]
fn a_small_chunk_and_a_small_r_change_nothing() {
    for mode in MODES {
        for table in ["--fingerprint", "--exact"] {
            for model in [GRID, REVISIT, RING, WIDE] {
                for workers in ["4"] {
                    let mut args = vec!["--workers", workers, mode, table];
                    args.extend(["--disable-opt", "ram-levels"]);
                    args.extend(model_args(model));
                    let plain = run(model, &args, &[PROBE]);
                    let name = format!("{model} {mode} {table} workers={workers}");
                    for settings in [
                        vec![PROBE, CHUNK],
                        vec![PROBE, CHUNK, ("--recent-states", "5")],
                    ] {
                        let small = run(model, &args, &settings);
                        assert_discovery_route(&small, &name);
                        assert_same_numbers(
                            &numbers(&small),
                            &numbers(&plain),
                            &format!("{name}: {settings:?}"),
                        );
                        assert_eq!(
                            results(&small, true),
                            results(&plain, true),
                            "{name}: {settings:?}"
                        );
                    }
                }
            }
        }
    }
}

#[test]
fn parity_numbers_equal_the_ordered_numbers() {
    for model in [GRID, REVISIT, RING, WIDE] {
        for workers in ["1", "4"] {
            let mut args = vec!["--workers", workers, "--tlc-parity", "--exact"];
            args.extend(model_args(model));
            let name = format!("{model} workers={workers}");
            let discovery = run(model, &args, &[PROBE]);
            assert!(discovery.events("seen_move").is_empty(), "{name}");
            args.extend(["--disable-opt", "seen-disk"]);
            let ordered = run(model, &args, &[PROBE]);
            assert!(ordered.events("seen_move").is_empty(), "{name}");
            assert!(
                published(&ordered)
                    .iter()
                    .all(|(_, _, path)| path == "ordered"),
                "{name}: the unmoved run is not on the ordered path"
            );
            assert_same_numbers(&numbers(&discovery), &numbers(&ordered), &name);
            assert_eq!(results(&discovery, true), results(&ordered, true), "{name}");
        }
    }
}

#[test]
fn deterministic_keeps_the_result_and_takes_discovery_numbers() {
    for model in [GRID, REVISIT, RING, WIDE, TWO_RULES] {
        for table in ["--fingerprint", "--exact"] {
            let mut args = vec!["--workers", "4", "--deterministic", table];
            args.extend(["--disable-opt", "ram-levels"]);
            args.extend(model_args(model));
            let name = format!("{model} {table}");
            let discovery = run(model, &args, &[PROBE]);
            assert_discovery_route(&discovery, &name);
            let mut ordered_args = args.clone();
            ordered_args.extend(["--disable-opt", "seen-disk"]);
            let ordered = run(model, &ordered_args, &[]);
            assert!(ordered.events("seen_move").is_empty(), "{name}");
            assert_eq!(
                results(&discovery, false),
                results(&ordered, false),
                "{name}"
            );
            let (new, old) = (trace_lengths(&discovery), trace_lengths(&ordered));
            assert_eq!(new, old, "{name}: trace lengths");
            if table == "--exact" && ![TWO_RULES, RING].contains(&model) {
                let mut parity_args = args.clone();
                parity_args[2] = "--tlc-parity";
                let parity = run(model, &parity_args, &[PROBE]);
                assert_same_numbers(
                    &numbers(&discovery),
                    &numbers(&parity),
                    &format!("{name}: parity"),
                );
            }
        }
    }
}

fn trace_lengths(run: &Run) -> Vec<(String, Option<usize>)> {
    run.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| {
            let steps = job["trace"]["steps"]
                .as_array()
                .or_else(|| job["trace"]["states"].as_array())
                .map(Vec::len);
            (job["property"].as_str().unwrap().to_string(), steps)
        })
        .collect()
}

#[test]
fn the_first_generated_transition_is_the_parent() {
    for mode in MODES {
        for workers in ["1", "4"] {
            let args = ["--workers", workers, mode, "--exact"];
            let discovery = run(TWO_RULES, &args, &[PROBE]);
            let steps: Vec<(String, Vec<String>)> = discovery.report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .filter(|job| job["trace"].is_object())
                .map(|job| {
                    let actions = job["trace"]["steps"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .skip(1)
                        .map(|step| step["action"]["name"].as_str().unwrap().to_string())
                        .collect();
                    (job["property"].as_str().unwrap().to_string(), actions)
                })
                .collect();
            let want =
                |property: &str, action: &str| (property.to_string(), vec![action.to_string()]);
            assert_eq!(
                steps,
                [want("never_one", "z_first"), want("never_two", "skip")],
                "{mode} workers={workers}"
            );
        }
    }
}

#[test]
fn the_seen_filter_is_refused_with_the_discovery_modes() {
    for mode in MODES {
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args([
                "check",
                GRID,
                "--engine",
                "native",
                mode,
                "--seen-filter-entries",
                "1000",
            ])
            .current_dir(env!("CARGO_MANIFEST_DIR"))
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(2), "{mode}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains(&format!(
                "--seen-filter-entries applies only to a search that numbers states in arrival order, not with {mode}"
            )),
            "{mode}: {stderr}"
        );
    }
}

#[test]
fn without_a_spill_folder_the_discovery_modes_run_in_memory() {
    for mode in MODES {
        let args = ["--workers", "4", mode, "--exact"];
        let blocked = run(TWO_RULES, &args, &[("XDG_CACHE_HOME", "/dev/null/none")]);
        assert!(blocked.events("seen_move").is_empty(), "{mode}");
        assert!(!blocked.report["jobs"].as_array().unwrap().is_empty());
        let free = run(TWO_RULES, &args, &[]);
        assert_eq!(results(&blocked, true), results(&free, true), "{mode}");
        if mode == "--tlc-parity" {
            let mut ordered_args = args.to_vec();
            ordered_args.extend(["--disable-opt", "seen-disk"]);
            let ordered = run(TWO_RULES, &ordered_args, &[]);
            assert_eq!(results(&blocked, true), results(&ordered, true), "{mode}");
        }
    }
}

const WIDE_AT_ONE: (&str, &str) = ("TALIA_TEST_RAM_WIDE", "1");

#[test]
fn the_levels_in_memory_number_like_the_files() {
    for mode in MODES {
        for table in ["--fingerprint", "--exact"] {
            for model in [GRID, REVISIT, RING, WIDE, TWO_RULES] {
                for workers in ["1", "4"] {
                    let mut args = vec!["--workers", workers, mode, table];
                    args.extend(model_args(model));
                    let name = format!("{model} {mode} {table} workers={workers}");
                    let memory = run(model, &args, &[PROBE]);
                    assert!(memory.events("seen_move").is_empty(), "{name}: moved");
                    args.extend(["--disable-opt", "ram-levels"]);
                    let files = run(model, &args, &[PROBE]);
                    assert_discovery_route(&files, &name);
                    assert!(!numbers(&files).is_empty(), "{name}: no states published");
                    assert_same_numbers(&numbers(&memory), &numbers(&files), &name);
                    assert_eq!(results(&memory, true), results(&files, true), "{name}");
                }
            }
        }
    }
}

#[test]
fn a_wide_level_goes_over_to_the_files_with_the_same_numbers() {
    for mode in MODES {
        for table in ["--fingerprint", "--exact"] {
            for model in [GRID, REVISIT, WIDE] {
                let mut args = vec![
                    "--workers",
                    "4",
                    mode,
                    table,
                    "--disable-opt",
                    "deterministic-at-once",
                ];
                args.extend(model_args(model));
                let name = format!("{model} {mode} {table}");
                let memory = run(model, &args, &[PROBE]);
                let over = run(model, &args, &[PROBE, WIDE_AT_ONE]);
                let moves = over.events("seen_move");
                assert!(!moves.is_empty(), "{name}: no move at a wide level");
                assert!(moves.iter().all(|m| m["rule"] == "wide"), "{name}");
                assert_same_numbers(&numbers(&over), &numbers(&memory), &name);
                assert_eq!(results(&over, true), results(&memory, true), "{name}");
                let mut one = args.clone();
                one[1] = "1";
                let single = run(model, &one, &[PROBE, WIDE_AT_ONE]);
                assert!(single.events("seen_move").is_empty(), "{name}: one worker");
                assert_same_numbers(&numbers(&single), &numbers(&memory), &name);
            }
        }
    }
}

#[test]
fn without_a_spill_folder_a_wide_level_stays_in_memory() {
    for mode in MODES {
        for table in ["--fingerprint", "--exact"] {
            let args = ["--workers", "4", mode, table];
            let blocked = run(
                TWO_RULES,
                &args,
                &[("XDG_CACHE_HOME", "/dev/null/none"), WIDE_AT_ONE],
            );
            assert!(blocked.events("seen_move").is_empty(), "{mode} {table}");
            let free = run(TWO_RULES, &args, &[]);
            assert_eq!(
                results(&blocked, true),
                results(&free, true),
                "{mode} {table}"
            );
        }
    }
}

#[test]
fn a_spill_in_the_middle_keeps_the_numbers() {
    for mode in MODES {
        for table in ["--fingerprint", "--exact"] {
            for model in [GRID, REVISIT, WIDE] {
                let mut args = vec!["--workers", "4", mode, table];
                args.extend(model_args(model));
                let name = format!("{model} {mode} {table}");
                let memory = run(model, &args, &[PROBE]);
                let spilled = run(model, &args, &[PROBE, SPILL_AT]);
                let rules: Vec<_> = spilled
                    .events("seen_move")
                    .iter()
                    .map(|event| event["rule"].as_str().unwrap_or("").to_string())
                    .collect();
                assert_eq!(
                    rules.first().map(String::as_str),
                    Some("spill"),
                    "{name}: {rules:?}"
                );
                assert_same_numbers(&numbers(&spilled), &numbers(&memory), &name);
                assert_eq!(results(&spilled, true), results(&memory, true), "{name}");
            }
        }
    }
}
