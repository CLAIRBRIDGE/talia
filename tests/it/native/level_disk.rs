use serde_json::Value;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

const GRID: &str = "tests/fixtures/level_disk/grid.tal";
const WIDE: &str = "tests/fixtures/level_disk/grid_wide.tal";
const SPILL_AT: (&str, &str) = ("TALIA_TEST_SPILL_AT_STATES", "60");
const CHUNK: (&str, &str) = ("TALIA_TEST_LEVEL_CHUNK", "7");
const SETTINGS: [&str; 8] = [
    "TALIA_TEST_SPILL_AT_STATES",
    "TALIA_TEST_LEVEL_CHUNK",
    "TALIA_TEST_LEVEL_JOIN",
    "TALIA_TEST_RESIDENT_AT_EXPANDED",
    "TALIA_TEST_LEVEL_BUDGET",
    "TALIA_TEST_LEVEL_DAMAGE",
    "TALIA_TEST_REFUSE_DIRECT_IO",
    "TALIA_TEST_DIRECT_IO_FAIL_AT",
];
const MODES: [&[&str]; 2] = [&["--exact"], &[]];
static FOLDER_ID: AtomicU64 = AtomicU64::new(0);

struct Folder(PathBuf);

impl Folder {
    fn new() -> Self {
        let id = FOLDER_ID.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("talia-level-disk-{}-{id}", std::process::id()));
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

struct Run {
    code: Option<i32>,
    report: Value,
    disk_levels: Vec<Value>,
    levels: Vec<Value>,
    moves: Vec<Value>,
    level_writes: Vec<Value>,
}

fn command(folder: &Folder, model: &str, args: &[&str], settings: &[(&str, &str)]) -> Command {
    command_budget(folder, model, args, settings, "4096")
}

fn command_budget(
    folder: &Folder,
    model: &str,
    args: &[&str],
    settings: &[(&str, &str)],
    budget: &str,
) -> Command {
    let log = folder.0.join("engine.jsonl");
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args([
            "check",
            model,
            "--engine",
            "native",
            "--json",
            "--memory-limit",
            budget,
        ])
        .arg("--engine-log")
        .arg(&log)
        .args(args)
        .args(super::incremental_encoding_args(args))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("XDG_CACHE_HOME", &folder.0)
        .env_remove("TALIA_NATIVE_DIAG");
    if super::level_compression_disabled_for_fixture() {
        command.args(["--disable-opt", "level-block-compression"]);
    }
    for setting in SETTINGS {
        command.env_remove(setting);
    }
    command.envs(settings.iter().copied());
    command
}

fn finish(folder: &Folder, output: std::process::Output, run: &str) -> Run {
    let report = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{run}: {error}: {}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    let log = std::fs::read_to_string(folder.0.join("engine.jsonl")).unwrap_or_default();
    let levels: Vec<Value> = log
        .lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .filter(|event| event["event"] == "level")
        .collect();
    let disk_levels = levels
        .iter()
        .filter(|event| event.get("read_ms").is_some())
        .cloned()
        .collect();
    assert_eq!(
        folder.spill_folders(),
        Vec::<PathBuf>::new(),
        "{run}: a spill folder is left"
    );
    let moves = log
        .lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .filter(|event| event["event"] == "level_move")
        .collect();
    Run {
        code: output.status.code(),
        report,
        disk_levels,
        levels,
        moves,
        level_writes: log
            .lines()
            .filter_map(|line| serde_json::from_str::<Value>(line).ok())
            .filter(|event| event["event"] == "level_file_written")
            .collect(),
    }
}

fn run(model: &str, args: &[&str], settings: &[(&str, &str)]) -> Run {
    let folder = Folder::new();
    let output = command(&folder, model, args, settings).output().unwrap();
    finish(&folder, output, &format!("{model} {args:?} {settings:?}"))
}

fn results(run: &Run, exact: bool) -> Value {
    fn strip(value: &Value, exact: bool) -> Value {
        match value {
            Value::Object(map) => Value::Object(
                map.iter()
                    .filter(|(key, _)| {
                        !["ms", "time", "seconds", "elapsed", "duration"]
                            .iter()
                            .any(|part| key.contains(part))
                            && (exact || key.as_str() != "trace")
                    })
                    .map(|(key, value)| (key.clone(), strip(value, exact)))
                    .collect(),
            ),
            Value::Array(items) => {
                Value::Array(items.iter().map(|item| strip(item, exact)).collect())
            }
            other => other.clone(),
        }
    }
    serde_json::json!({"code": run.code, "jobs": strip(&run.report["jobs"], exact)})
}

fn actuals(run: &Run) -> Vec<String> {
    run.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| job["actual"].as_str().unwrap_or_default().to_string())
        .filter(|actual| actual != "NotChecked")
        .collect()
}

fn assert_chunked(run: &Run, name: &str) {
    assert!(!run.disk_levels.is_empty(), "{name}: no level was on disk");
    let chunks = |level: &Value| level["chunks"].as_u64().unwrap();
    assert!(
        run.disk_levels.iter().any(|level| chunks(level) > 1),
        "{name}: one chunk per level"
    );
}

#[test]
fn a_level_on_disk_gives_the_report_of_the_level_in_ram() {
    for (workers, exact) in [("1", true), ("4", false)] {
        for mode in [&["--exact"][..], &["--fingerprint"][..]] {
            let mut args = vec![
                "--workers",
                workers,
                "--property",
                "corner",
                "--property",
                "bounded",
            ];
            args.extend(mode);
            let ram = run(GRID, &args, &[]);
            assert!(ram.disk_levels.is_empty());
            let disk = run(GRID, &args, &[SPILL_AT, CHUNK]);
            let name = format!("{args:?}");
            assert_chunked(&disk, &name);
            assert_eq!(results(&disk, exact), results(&ram, exact), "{name}");
            assert_compression(&disk.level_writes);
            assert_eq!(
                actuals(&disk),
                ["Holds", "Counterexample", "Holds"],
                "{name}"
            );
        }
    }
}

fn assert_compression(writes: &[Value]) {
    assert!(!writes.is_empty(), "no level files written");
    let total = |field: &str| {
        writes
            .iter()
            .map(|event| event[field].as_u64().unwrap())
            .sum::<u64>()
    };
    let blocks = total("compressed_blocks");
    let logical = total("logical_bytes");
    let physical = total("physical_bytes");
    assert!(logical > 0);
    if super::level_compression_disabled_for_fixture() {
        assert_eq!((blocks, physical), (0, logical));
    } else {
        assert!(blocks > 0 && physical < logical);
    }
    eprintln!(
        "CLI level storage: compressed_blocks={blocks} logical={logical} physical={physical}"
    );
}

#[test]
fn a_run_with_a_liveness_graph_and_graphs_on_disk_gives_each_report() {
    for workers in ["1", "4"] {
        for mode in MODES {
            let mut args = vec!["--workers", workers];
            args.extend(mode);
            let name = format!("{args:?}");
            let ram = run(GRID, &args, &[]);
            let disk = run(GRID, &args, &[SPILL_AT, CHUNK]);
            assert_chunked(&disk, &name);
            assert_eq!(
                results(&disk, workers == "1"),
                results(&ram, workers == "1"),
                "{name}"
            );
            let jobs = disk.report["jobs"].as_array().unwrap();
            assert!(
                jobs.iter().any(|job| job["property"] == "reaches_far"),
                "{jobs:?}"
            );
        }
    }
}

#[test]
fn a_chunk_that_ends_on_its_budget_leaves_its_positions_to_the_next_chunk() {
    for mode in MODES {
        let mut args = vec!["--workers", "1", "--property", "corner"];
        args.extend(mode);
        let ram = run(GRID, &args, &[]);
        let budget = ("TALIA_TEST_LEVEL_BUDGET", "1");
        let disk = run(
            GRID,
            &args,
            &[SPILL_AT, ("TALIA_TEST_LEVEL_CHUNK", "50"), budget],
        );
        assert!(
            disk.disk_levels.iter().any(|level| {
                let positions = level["frontier"].as_u64().unwrap();
                level["chunks"].as_u64().unwrap() > positions.div_ceil(50)
            }),
            "{mode:?}: {:?}",
            disk.disk_levels
        );
        assert_eq!(results(&disk, true), results(&ram, true), "{mode:?}");
    }
}

#[test]
fn a_renumbered_search_still_stops_at_the_disk_byte_budget() {
    let model = "tests/fixtures/level_disk/chunk.tal";
    let args = ["--workers", "1", "--exact", "--deterministic"];
    let disk = |bytes| {
        run(
            model,
            &args,
            &[
                ("TALIA_TEST_SPILL_AT_STATES", "1"),
                ("TALIA_TEST_SEEN_AT_STATES", "1"),
                ("TALIA_TEST_SEEN_EARLY", "0"),
                ("TALIA_TEST_LEVEL_CHUNK", "32"),
                ("TALIA_TEST_LEVEL_BUDGET", bytes),
            ],
        )
    };
    let loose = disk("1048576");
    let tight = disk("1");
    assert_eq!(actuals(&tight), ["Holds", "Holds"]);
    assert_eq!(results(&tight, true), results(&loose, true));
    let chunks = |run: &Run| {
        let level = run
            .disk_levels
            .iter()
            .find(|level| level["level"] == 1)
            .unwrap();
        assert_eq!(level["frontier"], 48);
        level["chunks"].as_u64().unwrap()
    };
    assert!(chunks(&loose) < 48);
    assert_eq!(chunks(&tight), 48);
}

#[test]
fn a_stop_inside_a_level_on_disk_gives_the_report_of_the_stop_in_ram() {
    for stop in [&["--stop-at-first"][..], &["--max-states", "700"][..]] {
        for mode in MODES {
            let mut args = vec!["--workers", "1", "--property", "corner"];
            args.extend(stop);
            args.extend(mode);
            let name = format!("{args:?}");
            let ram = run(GRID, &args, &[]);
            let disk = run(GRID, &args, &[SPILL_AT, CHUNK]);
            assert_chunked(&disk, &name);
            assert_eq!(results(&disk, true), results(&ram, true), "{name}");
        }
    }
}

#[test]
fn a_timeout_on_disk_ends_with_a_report_and_never_holds() {
    for mode in MODES {
        let mut args = vec!["--workers", "2", "--timeout", "1"];
        args.extend(mode);
        let disk = run(WIDE, &args, &[SPILL_AT, CHUNK]);
        assert!(
            !disk.disk_levels.is_empty(),
            "{mode:?}: the timeout came before a level on disk"
        );
        assert_eq!(disk.code, Some(1), "{mode:?}");
        assert!(
            actuals(&disk).iter().all(|actual| actual == "Timeout"),
            "{mode:?}: {}",
            disk.report
        );
    }
}

#[cfg(unix)]
#[test]
fn an_interrupt_on_disk_ends_with_a_report_and_never_holds() {
    for mode in MODES {
        an_interrupt_on_disk(mode);
    }
}

#[cfg(unix)]
fn an_interrupt_on_disk(mode: &[&str]) {
    let folder = Folder::new();
    let mut args = vec!["--workers", "2", "--timeout", "120"];
    args.extend(mode);
    let child = command(&folder, WIDE, &args, &[SPILL_AT, CHUNK])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let log = folder.0.join("engine.jsonl");
    let started = Instant::now();
    while !std::fs::read_to_string(&log)
        .unwrap_or_default()
        .contains("\"read_ms\"")
    {
        assert!(
            started.elapsed() < Duration::from_secs(60),
            "{mode:?}: no level on disk in 60 s"
        );
        std::thread::sleep(Duration::from_millis(20));
    }
    // SAFETY: the child is ours and still runs: it is waited on below.
    assert_eq!(
        unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGINT) },
        0
    );
    let output = child.wait_with_output().unwrap();
    let disk = finish(&folder, output, &format!("interrupt {mode:?}"));
    assert!(
        actuals(&disk).iter().all(|actual| actual != "Holds"),
        "{mode:?}: {}",
        disk.report
    );
    assert_ne!(disk.code, Some(0), "{mode:?}: {}", disk.report);
}

#[test]
fn a_damaged_level_file_ends_the_run_with_an_error() {
    for mode in MODES {
        let mut args = vec!["--workers", "1", "--property", "bounded"];
        args.extend(mode);
        let damage = ("TALIA_TEST_LEVEL_DAMAGE", "1");
        let disk = run(GRID, &args, &[SPILL_AT, CHUNK, damage]);
        assert_eq!(
            actuals(&disk),
            ["ToolError", "ToolError"],
            "{mode:?}: {}",
            disk.report
        );
        assert!(
            disk.report.to_string().contains("is damaged"),
            "{mode:?}: {}",
            disk.report
        );
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_file_system_without_direct_io_gives_the_report_and_a_log_line() {
    for mode in MODES {
        let mut args = vec!["--workers", "1", "--property", "corner", "--direct-io"];
        args.extend(mode);
        let ram = run(GRID, &args, &[]);
        let folder = Folder::new();
        let refuse = ("TALIA_TEST_REFUSE_DIRECT_IO", "1");
        let output = command(&folder, GRID, &args, &[SPILL_AT, CHUNK, refuse])
            .output()
            .unwrap();
        let log = std::fs::read_to_string(folder.0.join("engine.jsonl")).unwrap();
        let disk = finish(&folder, output, &format!("refused {mode:?}"));
        assert_chunked(&disk, &format!("{mode:?}"));
        assert_eq!(results(&disk, true), results(&ram, true), "{mode:?}");
        let fallbacks: Vec<Value> = log
            .lines()
            .filter_map(|line| serde_json::from_str::<Value>(line).ok())
            .filter(|event| event["event"] == "direct_io")
            .collect();
        assert!(
            !fallbacks.is_empty() && fallbacks.iter().all(|event| event["direct"] == false),
            "{mode:?}: {fallbacks:?}"
        );
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_failed_write_on_disk_ends_the_run_with_an_error() {
    for at in ["1", "3"] {
        for mode in MODES {
            let mut args = vec!["--workers", "1", "--property", "corner", "--direct-io"];
            args.extend(mode);
            let fail = ("TALIA_TEST_DIRECT_IO_FAIL_AT", at);
            let disk = run(GRID, &args, &[SPILL_AT, CHUNK, fail]);
            assert_eq!(
                actuals(&disk),
                ["ToolError"],
                "{at} {mode:?}: {}",
                disk.report
            );
            assert!(
                disk.report
                    .to_string()
                    .contains("cannot write native level file"),
                "{at} {mode:?}: {}",
                disk.report
            );
        }
    }
}

#[path = "level_disk/midlevel.rs"]
#[cfg(feature = "test-hooks")]
mod midlevel;

#[path = "level_disk/replay.rs"]
#[cfg(feature = "test-hooks")]
mod replay;
