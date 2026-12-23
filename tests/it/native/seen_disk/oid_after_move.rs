use super::*;

const LIVE: &str = "tests/fixtures/seen_disk/live_edges.tal";
const WIDE: &str = "tests/fixtures/live_cov/edges_wide.tal";
const TWINS: &str = "tests/fixtures/live_cov/edges_twins.tal";
const HUB: &str = "tests/fixtures/live_cov/edges_hub.tal";
const SYM: &str = "tests/fixtures/live_cov/sym_wide.tal";
const OFF: [&str; 2] = ["--disable-opt", "edge-ids-at-once"];
const MOVE_AT_20: (&str, &str) = ("TALIA_TEST_SEEN_AT_STATES", "20");
const FP16: (&str, &str) = ("TALIA_TEST_SEEN_FP_BITS", "16");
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

fn passes(run: &Run) -> (Vec<String>, u64) {
    let events = run.events("edge_pass");
    let modes = events
        .iter()
        .map(|event| event["mode"].as_str().unwrap().to_string())
        .collect();
    (
        modes,
        events.iter().map(|e| e["rows"].as_u64().unwrap()).sum(),
    )
}

fn only(modes: &[String], mode: &str, name: &str) {
    assert!(!modes.is_empty(), "{name}: no edge pass ran");
    assert!(modes.iter().all(|m| m == mode), "{name}: {modes:?}");
}

fn same_report(
    model: &str,
    args: &[&str],
    settings: &[(&str, &str)],
    name: &str,
    workers: &str,
    twins: bool,
) -> Run {
    let on = ended(run(model, args, settings), name);
    let off = ended(run(model, &with(args, &OFF), settings), name);
    assert!(!on.events("seen_move").is_empty(), "{name}: no move");
    let ((on_modes, on_rows), (off_modes, _)) = (passes(&on), passes(&off));
    only(&on_modes, "fingerprint", name);
    only(&off_modes, "sorted", name);
    assert!(on_rows > 0, "{name}");
    if twins {
        let found: u64 = on
            .events("edge_pass")
            .iter()
            .map(|event| event["twin_targets"].as_u64().unwrap())
            .sum();
        assert!(found > 0, "{name}: no twin target was resolved");
    }
    assert_eq!(on.code, off.code, "{name}");
    if workers == "1" {
        assert_eq!(results(&on, true), results(&off, true), "{name}");
    } else {
        assert_eq!(counts(&on), counts(&off), "{name}");
    }
    on
}

fn counts(run: &Run) -> Vec<String> {
    run.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| {
            format!(
                "{} {} {} {} {}",
                job["scenario"], job["property"], job["actual"], job["states"], job["transitions"]
            )
        })
        .collect()
}

#[test]
fn the_edges_after_the_move_equal_todays_protocol() {
    let cases: [(&str, &str, Vec<(&str, &str)>); 3] = [
        (
            "move at a level top",
            LIVE,
            vec![("TALIA_TEST_SPILL_AT_STATES", "60"), MOVE_AT_20],
        ),
        (
            "move at a level top, chunks",
            LIVE,
            vec![
                ("TALIA_TEST_SPILL_AT_STATES", "60"),
                ("TALIA_TEST_LEVEL_CHUNK", "7"),
                MOVE_AT_20,
            ],
        ),
        (
            "move inside a level",
            WIDE,
            vec![
                ("TALIA_TEST_SPILL_AT_STATES", "1500"),
                ("TALIA_TEST_LEVEL_JOIN", "50"),
                ("TALIA_TEST_RAM_WIDE", "100000"),
            ],
        ),
    ];
    for (case, model, settings) in cases {
        for mode in ["--exact", "--fingerprint"] {
            for spec in SPECS {
                for workers in WORKERS {
                    let name = format!("{case} {mode} {spec} {workers}");
                    let args = ["--scenario", spec, "--workers", workers, mode];
                    same_report(model, &args, &settings, &name, workers, false);
                }
            }
        }
    }
}

#[test]
fn twins_after_the_move_keep_their_own_ids() {
    for spec in SPECS {
        for workers in WORKERS {
            let name = format!("twins {spec} {workers}");
            let args = ["--scenario", spec, "--workers", workers, "--exact"];
            let settings = [FP16, ("TALIA_TEST_SPILL_AT_STATES", "2000")];
            same_report(TWINS, &args, &settings, &name, workers, true);
        }
    }
}

#[test]
fn twins_with_symmetry_after_the_move_keep_their_own_ids() {
    let trace = std::env::temp_dir().join(format!("talia-oid-sym-trace-{}", std::process::id()));
    let _ = std::fs::remove_file(&trace);
    let args = ["--workers", "1", "--exact", "--scenario", "sym_no_fair"];
    let memory = [FP16, ("TALIA_TEST_EDGE_TRACE", trace.to_str().unwrap())];
    ended(run(SYM, &args, &memory), "symmetry twins in memory");
    let mut keys = std::collections::BTreeMap::<String, std::collections::BTreeSet<String>>::new();
    for line in std::fs::read_to_string(&trace).unwrap().lines() {
        let row: Value = serde_json::from_str(line).unwrap();
        if row["row"] == "edge" && row["fp"].is_string() {
            keys.entry(row["fp"].to_string())
                .or_default()
                .insert(row["key"].to_string());
        }
    }
    let _ = std::fs::remove_file(&trace);
    assert!(
        keys.values().any(|set| set.len() > 1),
        "the model has no twins at 16 bits"
    );
    let settings = [
        FP16,
        ("TALIA_TEST_SPILL_AT_STATES", "300"),
        ("TALIA_TEST_SEEN_AT_STATES", "100"),
    ];
    for workers in ["1", "8"] {
        let name = format!("symmetry twins {workers}");
        let args = ["--workers", workers, "--exact"];
        same_report(SYM, &args, &settings, &name, workers, false);
    }
}

#[test]
fn a_stop_in_the_pass_ends_the_run_as_todays_protocol_does() {
    let base = [
        ("TALIA_TEST_SPILL_AT_STATES", "60"),
        MOVE_AT_20,
        ("TALIA_TEST_LEVEL_CHUNK", "3"),
    ];
    for stop in ["V1:memory", "V2:memory", "V1:interrupt"] {
        for workers in ["1", "4"] {
            let name = format!("stop {stop} {workers}");
            let mut settings = base.to_vec();
            settings.push(("TALIA_TEST_SEEN_STOP", stop));
            let args = ["--scenario", "fair_steps", "--workers", workers, "--exact"];
            let on = run(LIVE, &args, &settings);
            let off = run(LIVE, &with(&args, &OFF), &settings);
            assert_eq!(on.code, off.code, "{name}");
            assert_ne!(on.code, Some(0), "{name}");
            for run in [&on, &off] {
                for job in run.report["jobs"].as_array().unwrap() {
                    assert!(
                        job["actual"] != "Holds" || job["property"] == "<structural>",
                        "{name}: {job}"
                    );
                }
                let exits = run.events("exit_check");
                assert!(
                    exits.iter().all(|event| event["leftovers"] == 0),
                    "{name}: files left"
                );
            }
            assert_eq!(actuals(&on), actuals(&off), "{name}");
            let (modes, _) = passes(&on);
            assert!(
                modes.iter().all(|mode| mode == "fingerprint"),
                "{name}: {modes:?}"
            );
        }
    }
}

#[test]
fn a_hub_bucket_split_by_its_share_equals_todays_protocol() {
    let settings = [
        ("TALIA_TEST_SPILL_AT_STATES", "200"),
        ("TALIA_TEST_SEEN_AT_STATES", "100"),
        ("TALIA_TEST_EDGE_SWEEP_SHARE", "512"),
    ];
    for workers in ["1", "4"] {
        let name = format!("hub {workers}");
        let args = ["--scenario", "small", "--workers", workers, "--exact"];
        let on = same_report(HUB, &args, &settings, &name, workers, false);
        let splits: u64 = on
            .events("edge_pass")
            .iter()
            .map(|event| event["bucket_splits"].as_u64().unwrap())
            .sum();
        assert!(splits > 0, "{name}: no bucket was split by its share");
    }
}

#[test]
fn a_hub_at_a_real_memory_limit_stays_under_it() {
    let args = ["--scenario", "big", "--workers", "4", "--exact"];
    let limit_mb = if cfg!(target_os = "macos") {
        1536_u64
    } else {
        200
    };
    let limit = limit_mb.to_string();
    let mut settings = vec![("--memory-limit", limit.as_str()), ("--timeout", "110")];
    if cfg!(target_os = "macos") {
        settings.push(("--eviction-threshold", "0.25"));
    }
    let on = ended(run(HUB, &args, &settings), "big hub");
    assert!(
        on.report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .any(|job| job["states"] == 3_600_000),
        "{}",
        on.report
    );
    assert!(!on.events("spill").is_empty(), "the run did not spill");
    assert!(!on.events("seen_move").is_empty(), "the run did not move");
    let (modes, rows) = passes(&on);
    assert!(
        rows > 0 && modes.iter().all(|mode| mode == "fingerprint"),
        "{modes:?}"
    );
    let peak = on
        .events("memory")
        .iter()
        .filter_map(|event| event["resident"].as_u64())
        .max()
        .unwrap();
    assert!(
        peak < limit_mb << 20,
        "peak resident {peak} bytes reached the limit of {limit_mb} MiB"
    );
}
