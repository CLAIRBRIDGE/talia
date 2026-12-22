use serde_json::Value;
use std::process::Command;

const MODEL: &str = "tests/fixtures/report-graph/move.tal";

fn run(seam: Option<&str>, extra: &[&str], dir: &std::path::Path) -> (Value, String, Option<i32>) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .args([
            "check",
            MODEL,
            "--json",
            "--engine",
            "native",
            "--no-assumption-check",
            "--workers",
            "4",
        ])
        .args([
            "--graph",
            "--graph-dir",
            dir.to_str().unwrap(),
            "--memory-limit",
            "2048",
        ])
        .args(extra)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env_remove("TALIA_TEST_STOP_IN_MERGE");
    if let Some(seam) = seam {
        command.env("TALIA_TEST_STOP_IN_MERGE", seam);
    }
    let output = command.output().unwrap();
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    let report: Value = serde_json::from_str(&text).unwrap_or_else(|error| {
        panic!(
            "{error}: {text}\n{}",
            String::from_utf8_lossy(&output.stderr)
        )
    });
    (
        report,
        String::from_utf8_lossy(&output.stderr).into_owned(),
        output.status.code(),
    )
}

fn temp(name: &str) -> std::path::PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "talia-graph-dir-stop-{}-{name}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    dir
}

#[test]
fn a_memory_stop_while_the_graph_is_merged_keeps_the_verdict() {
    let clean = run(None, &[], &temp("clean")).0;
    let verdicts = |report: &Value| -> Vec<String> {
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|job| format!("{} {} {}", job["property"], job["actual"], job["matched"]))
            .collect()
    };
    assert!(
        verdicts(&clean).iter().any(|v| v.contains("Holds")),
        "{:#}",
        clean["jobs"]
    );
    for seam in ["rows:20", "edges:20"] {
        let dir = temp(&seam.replace(':', "-"));
        let (report, stderr, _) = run(Some(seam), &[], &dir);
        assert_eq!(
            verdicts(&report),
            verdicts(&clean),
            "{seam}: {:#}\n{stderr}",
            report["jobs"]
        );
        assert_eq!(report["graph_omitted"], "memory_limit", "{seam}");
        assert!(
            report["graph"].is_null() && report["graph_dir"].is_null(),
            "{seam}"
        );
        assert!(!dir.exists(), "{seam}: a folder was written");
        assert!(stderr.contains("was not written"), "{seam}: {stderr}");
    }
}

fn resident_samples(pid: u32) -> impl FnOnce() -> (Vec<u64>, String) {
    move || {
        let mut series = Vec::new();
        let mut highest = String::new();
        while let Ok(rollup) = std::fs::read_to_string(format!("/proc/{pid}/smaps_rollup")) {
            let Some(resident) = rollup
                .lines()
                .find_map(|line| line.strip_prefix("Rss:"))
                .and_then(|value| {
                    value
                        .trim()
                        .trim_end_matches("kB")
                        .trim()
                        .parse::<u64>()
                        .ok()
                })
            else {
                break;
            };
            if series.iter().all(|earlier| *earlier < resident) {
                highest = rollup;
            }
            series.push(resident);
            std::thread::sleep(std::time::Duration::from_millis(50));
        }
        (series, highest)
    }
}

#[test]
fn a_tight_limit_keeps_the_verdict_while_the_graph_is_made() {
    let limits = if cfg!(target_os = "macos") {
        ["288", "320"]
    } else {
        ["170", "200"]
    };
    for limit in limits {
        let dir = temp(&format!("limit-{limit}"));
        let engine_log = dir.with_extension("engine.jsonl");
        let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
        command.args(["check", "tests/fixtures/live_cov/cf1s_small.tal"]);
        if cfg!(target_os = "macos") {
            command.args(["--eviction-threshold", "0.40"]);
        }
        let child = command
            .args(["--property", "type_ok", "--json"])
            .args(["--engine", "native", "--fingerprint", "--workers", "4"])
            .args([
                "--graph",
                "--graph-dir",
                dir.to_str().unwrap(),
                "--memory-limit",
                limit,
            ])
            .arg("--engine-log")
            .arg(&engine_log)
            .arg("--engine-log-counters")
            .current_dir(env!("CARGO_MANIFEST_DIR"))
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        let sampler = std::thread::spawn(resident_samples(child.id()));
        let output = child.wait_with_output().unwrap();
        let (series, highest) = sampler.join().unwrap();
        println!(
            "memory-limit {limit}: Rss in kB every 50 ms: {series:?}\nat the highest sample:\n{highest}"
        );
        let log = std::fs::read_to_string(&engine_log).unwrap_or_default();
        let memory_lines: Vec<&str> = log
            .lines()
            .filter(|line| line.contains("memory") || line.contains("spill"))
            .collect();
        for line in &memory_lines[memory_lines.len().saturating_sub(12)..] {
            println!("engine log: {line}");
        }
        let _ = std::fs::remove_file(&engine_log);
        let text = String::from_utf8_lossy(&output.stdout).into_owned();
        let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
        let report: Value = serde_json::from_str(&text)
            .unwrap_or_else(|error| panic!("{limit}: {error}: {text}\n{stderr}"));
        let job = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == "type_ok")
            .unwrap();
        assert_eq!(job["actual"], "Holds", "{limit}: {job:#}\n{stderr}");
        match report["graph_omitted"].as_str() {
            None => assert!(dir.exists() && report["graph_dir"].is_string(), "{limit}"),
            Some(why) => {
                assert_eq!(why, "memory_limit", "{limit}");
                assert!(
                    report["graph_dir"].is_null() && !dir.exists(),
                    "{limit}: a graph folder was written"
                );
                assert!(stderr.contains("was not written"), "{limit}: {stderr}");
            }
        }
    }
}

fn export(limit: &str, name: &str) -> (Value, std::path::PathBuf) {
    let dir = temp(name);
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/live_cov/cf1s_small.tal",
            "--property",
            "type_ok",
            "--json",
        ])
        .args([
            "--engine",
            "native",
            "--fingerprint",
            "--deterministic",
            "--workers",
            "4",
        ])
        .args([
            "--graph",
            "--graph-dir",
            dir.to_str().unwrap(),
            "--memory-limit",
            limit,
        ])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    let report: Value = serde_json::from_str(&text).unwrap_or_else(|error| {
        panic!(
            "{limit}: {error}: {text}\n{}",
            String::from_utf8_lossy(&output.stderr)
        )
    });
    (report, dir)
}

#[test]
fn the_graph_export_completes_under_a_tight_limit_with_the_files_of_an_unlimited_run() {
    let limit = if cfg!(target_os = "macos") {
        "320"
    } else {
        "230"
    };
    let (tight, tight_dir) = export(limit, "tight");
    let (free, free_dir) = export("8192", "free");
    assert!(
        tight["graph_omitted"].is_null(),
        "{:#}",
        tight["graph_omitted"]
    );
    assert!(free["graph_omitted"].is_null());
    for file in ["steps.parquet", "states.parquet"] {
        assert_eq!(
            std::fs::read(tight_dir.join(file)).unwrap(),
            std::fs::read(free_dir.join(file)).unwrap(),
            "{file}"
        );
    }
    let meta = |dir: &std::path::Path| -> Value {
        let mut meta: Value =
            serde_json::from_slice(&std::fs::read(dir.join("meta.json")).unwrap()).unwrap();
        fn mask(value: &mut Value) {
            match value {
                Value::Object(map) => {
                    if map.contains_key("run") {
                        map.insert("run".into(), Value::Null);
                    }
                    map.values_mut().for_each(mask);
                }
                Value::Array(items) => items.iter_mut().for_each(mask),
                _ => {}
            }
        }
        mask(&mut meta);
        meta
    };
    assert_eq!(meta(&tight_dir), meta(&free_dir));
}
