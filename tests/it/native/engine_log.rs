use serde_json::Value;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const OLD: &str = "tests/fixtures/observe/engine_log_old";

#[path = "engine_log_memory.rs"]
mod memory;
#[cfg(feature = "test-hooks")]
#[path = "ordered_frontier_split.rs"]
mod ordered_frontier_split;

const CASES: &[(&str, &str, &[&str], bool)] = &[
    (
        "fixture",
        "tests/fixtures/observe/engine_log.tal",
        &[
            "--workers",
            "1",
            "--memory-limit",
            "2048",
            "--disable-opt",
            "liveness-search",
        ],
        true,
    ),
    (
        "ring4",
        "tests/fixtures/search-dedupe/ring.tal",
        &[
            "--workers",
            "4",
            "--no-assumption-check",
            "--memory-limit",
            "2048",
            "--disable-opt",
            "seen-disk",
        ],
        true,
    ),
    (
        "spill",
        "tests/fixtures/observe/engine_log_spill.tal",
        &["--workers", "1", "--memory-limit", "64"],
        false,
    ),
];

fn scratch(test: &str) -> PathBuf {
    let folder =
        std::env::temp_dir().join(format!("talia-engine-log-{test}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).unwrap();
    folder
}

const SPILL_AT: (&str, &str) = ("TALIA_TEST_SPILL_AT_STATES", "1568");

const WATCH_LIMIT: (&str, &str) = ("TALIA_TEST_MEMORY_WATCH_LIMIT_MB", "2048");

fn settings(case: &str) -> &'static [(&'static str, &'static str)] {
    if case == "spill" {
        &[SPILL_AT, WATCH_LIMIT]
    } else {
        &[]
    }
}

fn assert_spilled(case: &str, events: &BTreeMap<String, Vec<Value>>) {
    let spills = events.get("spill").map_or(&[][..], Vec::as_slice);
    assert_eq!(spills.len(), 1, "{case}: the run did not spill");
    assert_eq!(spills[0]["complete"], true, "{case}: {}", spills[0]);
    assert_eq!(
        text(&spills[0]["states"]),
        SPILL_AT.1,
        "{case}: {}",
        spills[0]
    );
}

fn check(folder: &Path, model: &str, arguments: &[&str], log: &[&str]) -> Output {
    check_with(folder, model, arguments, log, &[])
}

fn check_with(
    folder: &Path,
    model: &str,
    arguments: &[&str],
    log: &[&str],
    settings: &[(&str, &str)],
) -> Output {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", model, "--engine", "native", "--json", "--exact"])
        .args(arguments)
        .args(log)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("XDG_CACHE_HOME", folder.join("cache"))
        .env_remove("TALIA_NATIVE_DIAG")
        .env_remove("TALIA_TEST_EXPANSION_BATCH_SOURCES")
        .env_remove("TALIA_TEST_PUBLICATION_CACHES")
        .env_remove(SPILL_AT.0)
        .envs(settings.iter().copied())
        .output()
        .unwrap();
    assert!(
        output.status.code().is_some_and(|code| code <= 1),
        "talia check {model}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

type Line = (String, Vec<(String, String)>);

fn old_lines(case: &str) -> (Vec<Line>, usize) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(OLD)
        .join(format!("{case}.txt"));
    let text = std::fs::read_to_string(path).unwrap();
    let mut levels = None;
    let mut lines = Vec::new();
    for line in text.lines() {
        if let Some(comment) = line.strip_prefix('#') {
            let words: Vec<&str> = comment.split_whitespace().collect();
            levels = words
                .windows(3)
                .find(|window| window[1] == "level" && window[2] == "lines,")
                .and_then(|window| window[0].parse().ok());
            continue;
        }
        let mut words = line.strip_prefix("DIAG ").unwrap().split(' ');
        let first = words.next().unwrap();
        let (name, mut pairs) = match first.split_once('=') {
            Some(("encode_ms", value)) => ("encode".to_string(), vec![("ms".into(), value.into())]),
            Some((name, value)) => (
                name.to_string(),
                vec![(name.to_string(), value.to_string())],
            ),
            None => (first.replace('-', "_"), vec![]),
        };
        pairs.extend(words.map(|pair| {
            let (key, value) = pair.split_once('=').unwrap();
            (key.to_string(), value.to_string())
        }));
        lines.push((name, pairs));
    }
    let count = lines.iter().filter(|(name, _)| name == "level").count();
    (lines, levels.unwrap_or(count))
}

fn log_events(path: &Path) -> Vec<Value> {
    let text = std::fs::read_to_string(path).unwrap();
    let mut lines: Vec<Value> = text
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    assert_eq!(lines[0]["schema"], "talia-engine-log-v1", "{text}");
    assert_eq!(lines[0]["event"], "start");
    let end = lines.last().unwrap();
    assert_eq!(end["event"], "end", "{text}");
    assert_eq!(
        end["events"].as_u64(),
        Some(lines.len() as u64 - 2),
        "{text}"
    );
    lines.pop();
    lines.remove(0);
    for line in &lines {
        assert!(line["t_ms"].is_number(), "{line}");
    }
    lines
}

fn events(path: &Path) -> BTreeMap<String, Vec<Value>> {
    group_events(log_events(path))
}

fn group_events(lines: Vec<Value>) -> BTreeMap<String, Vec<Value>> {
    let mut events: BTreeMap<String, Vec<Value>> = BTreeMap::new();
    for line in lines {
        events
            .entry(line["event"].as_str().unwrap().to_string())
            .or_default()
            .push(line);
    }
    events
}

fn text(value: &Value) -> String {
    match value {
        Value::String(text) => text.clone(),
        other => other.to_string(),
    }
}

fn volatile(key: &str) -> bool {
    key.ends_with("ms") || key == "resident"
}

fn same(case: &str, name: &str, old: &[(String, String)], new: &Value, changed: &[&str]) {
    for (key, value) in old {
        let got = &new[key.as_str()];
        assert!(!got.is_null(), "{case}: event {name} has no {key}: {new}");
        if !volatile(key) && !changed.contains(&key.as_str()) {
            assert_eq!(&text(got), value, "{case}: {name}.{key}: {new}");
        }
    }
}

fn legacy_value<'a>(line: &'a [(String, String)], key: &str) -> &'a str {
    &line.iter().find(|(name, _)| name == key).unwrap().1
}

fn number(event: &Value, key: &str) -> u64 {
    event[key]
        .as_u64()
        .unwrap_or_else(|| panic!("missing unsigned {key}: {event}"))
}

#[test]
fn each_old_diagnostic_line_has_an_event_with_the_same_numbers() {
    let folder = scratch("old-lines");
    for (case, model, arguments, counters) in CASES {
        let log = folder.join(format!("{case}.jsonl"));
        let log = log.to_string_lossy().into_owned();
        let mut options = vec![
            "--engine-log",
            log.as_str(),
            "--disable-opt",
            "batch-publication",
        ];
        if *counters {
            options.push("--engine-log-counters");
        }
        if *case == "spill" {
            options.extend(["--disable-opt", "row-slabs"]);
        }
        check_with(&folder, model, arguments, &options, settings(case));
        let lines = log_events(Path::new(&log));
        let (old, levels) = old_lines(case);
        memory::assert_initial_pair(case, &old, &lines);
        let events = group_events(lines);
        assert!(
            events.keys().all(|name| !name.starts_with("ordered_")),
            "{case}"
        );
        for memory in &events["memory"] {
            memory::assert_charge(memory);
        }
        let mut by_name: BTreeMap<&str, Vec<&Vec<(String, String)>>> = BTreeMap::new();
        for (name, pairs) in &old {
            if name != "memory" {
                by_name.entry(name).or_default().push(pairs);
            }
        }
        for (name, old) in by_name {
            let new = events
                .get(name)
                .unwrap_or_else(|| panic!("{case}: no event {name}"));
            match name {
                "spill" => {
                    assert_eq!(old.len(), 1, "{case}: {name}");
                    assert_spilled(case, &events);
                    same(case, name, old[0], &new[0], &["bytes"]);
                    let payload: u64 = legacy_value(old[0], "bytes").parse().unwrap();
                    assert_eq!(
                        events["spill_write"]
                            .iter()
                            .map(|write| number(write, "bytes"))
                            .sum::<u64>(),
                        payload
                    );
                    assert_eq!(
                        number(&new[0], "bytes"),
                        payload + number(&new[0], "states") * 28
                    );
                }
                "level" => {
                    assert_eq!(new.len(), levels, "{case}: level events");
                    let (total, kept) = (old.len(), old.len() / 2);
                    for (index, line) in old.iter().enumerate() {
                        let at = if index < kept {
                            index
                        } else {
                            levels - total + index
                        };
                        same(case, name, line, &new[at], &[]);
                    }
                }
                "encode" => assert!(!new.is_empty(), "{case}: {name}"),
                _ => {
                    assert_eq!(new.len(), old.len(), "{case}: {name}: {new:?}");
                    for (old, new) in old.iter().zip(new) {
                        same(case, name, old, new, &[]);
                    }
                }
            }
        }
    }
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn the_report_and_stderr_are_the_same_with_the_engine_log_on() {
    let folder = scratch("off");
    for (case, model, arguments, _) in CASES {
        let plain = check_with(&folder, model, arguments, &[], settings(case));
        let log = folder.join(format!("{case}.jsonl"));
        let log = log.to_string_lossy().into_owned();
        for options in [
            vec!["--engine-log", log.as_str()],
            vec!["--engine-log", log.as_str(), "--engine-log-counters"],
        ] {
            let observed = check_with(&folder, model, arguments, &options, settings(case));
            assert_eq!(
                plain.status.code(),
                observed.status.code(),
                "{case} {options:?}"
            );
            assert_eq!(
                String::from_utf8_lossy(&plain.stdout),
                String::from_utf8_lossy(&observed.stdout),
                "{case} {options:?}: the report changed"
            );
            assert_eq!(
                String::from_utf8_lossy(&plain.stderr),
                String::from_utf8_lossy(&observed.stderr),
                "{case} {options:?}: stderr changed"
            );
            let events = events(Path::new(&log));
            assert!(events.contains_key("search"), "{case}");
            for memory in &events["memory"] {
                memory::assert_charge(memory);
            }
            if *case == "spill" {
                assert_spilled(case, &events);
            }
        }
    }
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn the_hidden_diagnostic_setting_prints_nothing() {
    let folder = scratch("hidden");
    let (_, model, arguments, _) = CASES[0];
    let plain = check(&folder, model, arguments, &[]);
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", model, "--engine", "native", "--json", "--exact"])
        .args(arguments)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env(
            "TALIA_NATIVE_DIAG",
            "liveness,check-stats,action-cache-stats,time-encode",
        )
        .output()
        .unwrap();
    assert_eq!(plain.stdout, output.stdout);
    assert_eq!(
        plain.stderr,
        output.stderr,
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let _ = std::fs::remove_dir_all(&folder);
}
