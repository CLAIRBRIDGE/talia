use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

const GRID: &str = "tests/fixtures/level_disk/grid.tal";
const REVISIT: &str = "tests/fixtures/observe/spill_revisit.tal";
const RING: &str = "tests/fixtures/seen_disk/ring.tal";
const WIDE: &str = "tests/fixtures/seen_disk/revisit_wide.tal";
const SPILL_AT: (&str, &str) = ("TALIA_TEST_SPILL_AT_STATES", "60");
const CHUNK: (&str, &str) = ("TALIA_TEST_LEVEL_CHUNK", "7");
const SEEN_AT: (&str, &str) = ("TALIA_TEST_SEEN_AT_STATES", "100");
const SETTINGS: [&str; 27] = [
    "TALIA_TEST_MEMORY_PERIOD_MS",
    "TALIA_TEST_CLAIM_STAGGER_US",
    "TALIA_TEST_HOLD_SOURCE",
    "TALIA_TEST_HOLD_INIT_CHUNK",
    "TALIA_TEST_RAM_MB",
    "TALIA_TEST_RAM_WIDE",
    "TALIA_TEST_FAIL_CONFIRM_PARENT_ID",
    "TALIA_TEST_PUBLICATION_ORDER",
    "TALIA_TEST_FLAT_SORT_BYTES",
    "TALIA_TEST_LIVENESS_EDGE_FACTS",
    "TALIA_TEST_SEEN_FP_BITS",
    "TALIA_TEST_LATE_BUFFER",
    "TALIA_TEST_SPILL_AT_STATES",
    "TALIA_TEST_LEVEL_CHUNK",
    "TALIA_TEST_LEVEL_JOIN",
    "TALIA_TEST_RESIDENT_AT_EXPANDED",
    "TALIA_TEST_LEVEL_BUDGET",
    "TALIA_TEST_LEVEL_DAMAGE",
    "TALIA_TEST_SEEN_AT_STATES",
    "TALIA_TEST_SEEN_EARLY",
    "TALIA_TEST_SEEN_IDS",
    "TALIA_TEST_SEEN_READS",
    "TALIA_TEST_SEEN_FAULT",
    "TALIA_TEST_SEEN_STOP",
    "TALIA_TEST_REFUSE_DIRECT_IO",
    "TALIA_TEST_JOIN_TRIM_STEP",
    "TALIA_TEST_RESIDENT_MOVE_AT_STATES",
];
static FOLDER_ID: AtomicU64 = AtomicU64::new(0);

struct Folder(PathBuf);

impl Folder {
    fn new() -> Self {
        let id = FOLDER_ID.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("talia-seen-disk-{}-{id}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn spill_folders(&self) -> Vec<PathBuf> {
        fn walk(path: &Path, found: &mut Vec<PathBuf>) {
            for entry in std::fs::read_dir(path).into_iter().flatten().flatten() {
                let path = entry.path();
                if path.is_dir() {
                    if entry
                        .file_name()
                        .to_string_lossy()
                        .starts_with("native-spill-")
                    {
                        found.push(path.clone());
                    }
                    walk(&path, found);
                }
            }
        }
        let mut found = Vec::new();
        walk(&self.0, &mut found);
        found
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

pub(super) struct Run {
    pub(super) code: Option<i32>,
    pub(super) report: Value,
    pub(super) events: Vec<Value>,
}

impl Run {
    pub(super) fn events(&self, name: &str) -> Vec<&Value> {
        self.events
            .iter()
            .filter(|event| event["event"] == name)
            .collect()
    }

    pub(super) fn confirmed(&self, field: &str) -> u64 {
        self.events("confirm")
            .iter()
            .map(|event| event[field].as_u64().unwrap())
            .sum()
    }
}

const RUN_LIMIT: Duration = Duration::from_secs(120);

pub(super) fn run(model: &str, args: &[&str], settings: &[(&str, &str)]) -> Run {
    run_within(model, args, settings, RUN_LIMIT)
}

pub(super) fn run_within(
    model: &str,
    args: &[&str],
    settings: &[(&str, &str)],
    limit: Duration,
) -> Run {
    let folder = Folder::new();
    let log = folder.0.join("engine.jsonl");
    let limit_mb = settings
        .iter()
        .find(|(name, _)| *name == "--memory-limit")
        .map_or("4096", |(_, value)| *value);
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args(["check", model, "--engine", "native", "--json"])
        .args(if limit_mb == "default" {
            vec![]
        } else {
            vec!["--memory-limit", limit_mb]
        })
        .arg("--engine-log")
        .arg(&log)
        .args(args)
        .args(super::incremental_encoding_args(args))
        .args(
            settings
                .iter()
                .filter(|(name, _)| name.starts_with("--") && *name != "--memory-limit")
                .flat_map(|(name, value)| [*name, *value]),
        )
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("XDG_CACHE_HOME", &folder.0)
        .env_remove("TALIA_NATIVE_DIAG");
    if super::level_compression_disabled_for_fixture() {
        command.args(["--disable-opt", "level-block-compression"]);
    }
    for setting in SETTINGS {
        command.env_remove(setting);
    }
    command.envs(
        settings
            .iter()
            .filter(|(name, _)| !name.starts_with("--"))
            .copied(),
    );
    let (out, err) = (folder.0.join("stdout"), folder.0.join("stderr"));
    command
        .stdout(std::fs::File::create(&out).unwrap())
        .stderr(std::fs::File::create(&err).unwrap());
    let name = format!("{model} {args:?} {settings:?}");
    let mut child = command.spawn().unwrap();
    let started = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if started.elapsed() > limit {
            let _ = child.kill();
            let _ = child.wait();
            panic!("{name}: talia check did not end in {limit:?} (a hang)");
        }
        std::thread::sleep(Duration::from_millis(20));
    };
    let (stdout, stderr) = (std::fs::read(&out).unwrap(), std::fs::read(&err).unwrap());
    let report = serde_json::from_slice(&stdout).unwrap_or_else(|error| {
        panic!(
            "{name}: {error}: {}\n{}",
            String::from_utf8_lossy(&stdout),
            String::from_utf8_lossy(&stderr)
        )
    });
    let events = std::fs::read_to_string(&log)
        .unwrap_or_default()
        .lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .collect();
    assert_eq!(
        folder.spill_folders(),
        Vec::<PathBuf>::new(),
        "{name}: a spill folder is left"
    );
    Run {
        code: status.code(),
        report,
        events,
    }
}

pub(super) fn results(run: &Run, traces: bool) -> Value {
    fn strip(value: &Value, traces: bool) -> Value {
        match value {
            Value::Object(map) => Value::Object(
                map.iter()
                    .filter(|(key, _)| {
                        !["ms", "time", "seconds", "elapsed", "duration"]
                            .iter()
                            .any(|part| key.contains(part))
                            && (traces || key.as_str() != "trace")
                    })
                    .map(|(key, value)| (key.clone(), strip(value, traces)))
                    .collect(),
            ),
            Value::Array(items) => {
                Value::Array(items.iter().map(|item| strip(item, traces)).collect())
            }
            other => other.clone(),
        }
    }
    serde_json::json!({"code": run.code, "jobs": strip(&run.report["jobs"], traces)})
}

pub(super) fn actuals(run: &Run) -> Vec<String> {
    run.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| job["actual"].as_str().unwrap_or_default().to_string())
        .collect()
}

pub(super) fn assert_moved(run: &Run, name: &str, late: bool) {
    assert!(
        !run.events("seen_move").is_empty(),
        "{name}: the seen set did not move"
    );
    assert!(run.confirmed("candidates") > 0, "{name}: no candidate");
    assert!(
        run.confirmed("seen") > 0,
        "{name}: no candidate was found in a run"
    );
    if late {
        assert!(run.confirmed("late") > 0, "{name}: no late state");
    }
    assert_eq!(run.confirmed("late"), run.confirmed("stored"), "{name}");
}

#[test]
fn a_moved_seen_set_gives_the_report_of_the_seen_set_in_ram() {
    let cases: [(&str, &[(&str, &str)]); 5] = [
        ("plain", &[]),
        ("sweeps", &[("--recent-states", "5")]),
        ("late buffer", &[("TALIA_TEST_LATE_BUFFER", "96")]),
        ("pages", &[("TALIA_TEST_SEEN_READS", "pages")]),
        (
            "sequence",
            &[
                ("TALIA_TEST_SEEN_READS", "sequence"),
                ("--recent-states", "3"),
            ],
        ),
    ];
    let grid = ["--property", "corner", "--property", "bounded"];
    for (model, select) in [(GRID, &grid[..]), (REVISIT, &[]), (RING, &[])] {
        let mut args = vec!["--workers", "1", "--fingerprint"];
        args.extend(select);
        let ram = run(model, &args, &[]);
        assert!(ram.events("seen_move").is_empty());
        for (case, extra) in cases {
            let mut settings = vec![SPILL_AT, CHUNK, SEEN_AT];
            settings.extend_from_slice(extra);
            let disk = run(model, &args, &settings);
            let name = format!("{model} {case}");
            assert_moved(&disk, &name, model != GRID);
            assert_eq!(results(&disk, true), results(&ram, true), "{name}");
        }
    }
}

#[test]
fn the_ring_model_has_each_record() {
    let ram = run(RING, &["--workers", "1", "--fingerprint"], &[]);
    let actuals = actuals(&ram);
    assert!(
        actuals
            .iter()
            .filter(|actual| *actual == "Counterexample")
            .count()
            >= 2,
        "{actuals:?}"
    );
    assert!(
        actuals.iter().any(|actual| actual == "Holds"),
        "{actuals:?}"
    );
    assert!(ram.report.to_string().contains("eadlock"), "{}", ram.report);
}

#[test]
fn a_spill_without_the_move_has_no_seen_files() {
    let args = ["--workers", "1", "--fingerprint"];
    let ram = run(RING, &args, &[]);
    let disk = run(RING, &args, &[SPILL_AT, CHUNK]);
    assert!(disk.events("seen_move").is_empty() && disk.events("confirm").is_empty());
    assert!(!disk.events("spill").is_empty());
    assert_eq!(results(&disk, true), results(&ram, true));
}

#[test]
fn tier_merges_give_the_report_of_ram() {
    let args = ["--workers", "1", "--fingerprint"];
    let ram = run(WIDE, &args, &[]);
    let settings = [
        SPILL_AT,
        ("TALIA_TEST_LEVEL_CHUNK", "50"),
        SEEN_AT,
        ("--recent-states", "1"),
        ("--timeout", "110"),
    ];
    let disk = run(WIDE, &args, &settings);
    assert_moved(&disk, "wide", true);
    assert!(disk.confirmed("merges") > 0, "no tier merge");
    assert_eq!(actuals(&disk), ["Holds", "Holds", "Counterexample"]);
    assert_eq!(results(&disk, true), results(&ram, true));
}

#[test]
fn the_switch_turns_the_move_off_and_changes_no_result() {
    for mode in ["--fingerprint", "--exact"] {
        for model in [REVISIT, RING] {
            let on = run(
                model,
                &["--workers", "1", mode],
                &[SPILL_AT, CHUNK, SEEN_AT],
            );
            let args = ["--workers", "1", mode, "--disable-opt", "seen-disk"];
            let off = run(model, &args, &[SPILL_AT, CHUNK, SEEN_AT]);
            let name = format!("{model} {mode}");
            assert!(!on.events("seen_move").is_empty(), "{name}");
            assert!(off.events("seen_move").is_empty(), "{name}");
            assert!(off.events("confirm").is_empty(), "{name}");
            assert!(!off.events("spill").is_empty(), "{name}");
            assert_eq!(results(&off, true), results(&on, true), "{name}");
        }
    }
}

#[path = "seen_disk/bounded.rs"]
#[cfg(feature = "test-hooks")]
mod bounded;
#[path = "seen_disk/default_ceiling.rs"]
#[cfg(feature = "test-hooks")]
mod default_ceiling;
#[path = "seen_disk/det_sweep.rs"]
#[cfg(feature = "test-hooks")]
mod det_sweep;
#[path = "seen_disk/discovery.rs"]
#[cfg(feature = "test-hooks")]
mod discovery;
#[path = "seen_disk/double_id.rs"]
#[cfg(feature = "test-hooks")]
mod double_id;
#[path = "seen_disk/double_id_routes.rs"]
#[cfg(feature = "test-hooks")]
mod double_id_routes;
#[path = "seen_disk/early.rs"]
#[cfg(feature = "test-hooks")]
mod early;
#[path = "seen_disk/edge_routes.rs"]
#[cfg(feature = "test-hooks")]
mod edge_routes;
#[path = "seen_disk/error_stops.rs"]
mod error_stops;
#[path = "seen_disk/exact.rs"]
#[cfg(feature = "test-hooks")]
mod exact;
#[path = "seen_disk/faults.rs"]
#[cfg(feature = "test-hooks")]
mod faults;
#[path = "seen_disk/filter.rs"]
#[cfg(feature = "test-hooks")]
mod filter;
#[path = "seen_disk/ids.rs"]
#[cfg(feature = "test-hooks")]
mod ids;
#[path = "seen_disk/joins.rs"]
#[cfg(feature = "test-hooks")]
mod joins;
#[path = "seen_disk/level_end_trim.rs"]
#[cfg(feature = "test-hooks")]
mod level_end_trim;
#[path = "seen_disk/live_cov_deterministic.rs"]
#[cfg(feature = "test-hooks")]
mod live_cov_deterministic;
#[path = "seen_disk/live_cov_edges.rs"]
#[cfg(feature = "test-hooks")]
mod live_cov_edges;
#[path = "seen_disk/live_cov_stops.rs"]
#[cfg(feature = "test-hooks")]
mod live_cov_stops;
#[path = "seen_disk/live_cov_trace.rs"]
#[cfg(feature = "test-hooks")]
mod live_cov_trace;
#[path = "seen_disk/live_cov_verdicts.rs"]
#[cfg(feature = "test-hooks")]
mod live_cov_verdicts;
#[path = "seen_disk/liveness_edges.rs"]
#[cfg(feature = "test-hooks")]
mod liveness_edges;
#[path = "seen_disk/liveness_rows.rs"]
#[cfg(feature = "test-hooks")]
mod liveness_rows;
#[path = "seen_disk/n1_instruments.rs"]
#[cfg(feature = "test-hooks")]
mod n1_instruments;
#[path = "seen_disk/oid_after_move.rs"]
#[cfg(feature = "test-hooks")]
mod oid_after_move;
#[path = "seen_disk/oid_fp_det.rs"]
#[cfg(feature = "test-hooks")]
mod oid_fp_det;
#[path = "seen_disk/oid_graph_ids.rs"]
#[cfg(feature = "test-hooks")]
mod oid_graph_ids;
#[path = "seen_disk/oid_renumber.rs"]
#[cfg(feature = "test-hooks")]
mod oid_renumber;
#[cfg(feature = "test-hooks")]
mod oid_stops;
#[path = "seen_disk/oid_view_order.rs"]
#[cfg(feature = "test-hooks")]
mod oid_view_order;
#[path = "seen_disk/ordered_route.rs"]
mod ordered_route;
#[path = "seen_disk/recent.rs"]
#[cfg(feature = "test-hooks")]
mod recent;
#[path = "seen_disk/recorded_before_move.rs"]
#[cfg(feature = "test-hooks")]
mod recorded_before_move;
#[path = "seen_disk/route_always.rs"]
mod route_always;
#[path = "seen_disk/route_keys.rs"]
mod route_keys;
#[path = "seen_disk/safety_edge_log.rs"]
#[cfg(feature = "test-hooks")]
mod safety_edge_log;
#[path = "seen_disk/stop_place.rs"]
mod stop_place;
#[path = "seen_disk/stops.rs"]
#[cfg(feature = "test-hooks")]
mod stops;
#[path = "seen_disk/workers.rs"]
mod workers;
