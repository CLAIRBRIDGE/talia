use serde_json::Value;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

pub(super) const MODELS: &[&str] = &[
    "examples/public/ports/DieHard/model.tal",
    "tests/fixtures/fixed-keys.tal",
    "tests/fixtures/derived.tal",
];

fn scratch(test: &str) -> PathBuf {
    let folder = std::env::temp_dir().join(format!("talia-observe-{test}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).unwrap();
    folder
}

fn talia(arguments: &[&str]) -> std::process::Output {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(arguments)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .unwrap();
    assert!(
        output.status.success() || output.status.code() == Some(1),
        "talia {arguments:?}: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    output
}

fn files(folder: &Path) -> BTreeMap<String, Vec<u8>> {
    std::fs::read_dir(folder)
        .unwrap()
        .map(|entry| {
            let path = entry.unwrap().path();
            let name = path.file_name().unwrap().to_string_lossy().into_owned();
            (name, std::fs::read(&path).unwrap())
        })
        .collect()
}

fn read_json(path: &Path) -> Value {
    serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap()
}

fn phases(profile: &Value, command: &str) -> BTreeMap<String, Value> {
    assert_eq!(profile["schema"], "talia-profile-v1");
    assert_eq!(profile["command"], command);
    assert!(profile["allocated_bytes"].is_string());
    assert!(profile["top"]["phase"].is_string());
    let mut out = BTreeMap::new();
    for phase in profile["phases"].as_array().unwrap() {
        assert!(phase["calls"].as_u64().unwrap() >= 1);
        assert!(phase["wall_ns"].is_u64() && phase["self_ns"].is_u64());
        assert!(phase["allocated_bytes"].is_null() || phase["allocated_bytes"].is_u64());
        assert!(
            phase["counts"]
                .as_object()
                .unwrap()
                .values()
                .all(Value::is_u64)
        );
        let name = phase["phase"].as_str().unwrap().to_string();
        let exact = serde_json::json!({ "calls": phase["calls"], "counts": phase["counts"] });
        assert!(out.insert(name, exact).is_none(), "one row per phase");
    }
    out
}

fn count(phases: &BTreeMap<String, Value>, phase: &str, key: &str) -> u64 {
    phases[phase]["counts"][key]
        .as_u64()
        .unwrap_or_else(|| panic!("{phase} has no count {key}"))
}

#[test]
fn compile_profile_counts_repeat_and_the_files_do_not_change() {
    let folder = scratch("compile");
    for (index, model) in MODELS.iter().enumerate() {
        let out = |name: &str| folder.join(format!("{index}-{name}"));
        let path = |name: &str| out(name).to_string_lossy().into_owned();
        talia(&["compile", model, "--out", &path("plain")]);
        for run in ["a", "b"] {
            talia(&[
                "compile",
                model,
                "--out",
                &path(run),
                "--profile",
                &path(&format!("{run}.json")),
                "--emitter-log",
                &path(&format!("{run}.jsonl")),
            ]);
            assert!(
                files(&out("plain")) == files(&out(run)),
                "{model}: the files changed"
            );
        }
        let first = phases(&read_json(&out("a.json")), "compile");
        let second = phases(&read_json(&out("b.json")), "compile");
        assert_eq!(first, second, "{model}: a count does not repeat");
        for phase in ["load", "load/parse", "check", "resolve", "lower", "print"] {
            assert!(first.contains_key(phase), "{model}: no phase {phase}");
        }
        assert!(first.contains_key("lower/pick-guards") && first.contains_key("lower/simplify"));
        let written = files(&out("plain"));
        if first["print"]["calls"] == 1 {
            let main = written["Model.tla"].len() as u64;
            assert_eq!(count(&first, "print", "main_bytes"), main, "{model}");
            let configs = written.keys().filter(|name| name.ends_with(".cfg")).count() as u64;
            assert_eq!(count(&first, "print", "jobs"), configs, "{model}");
        }
        if first["lower/pick-guards"]["calls"] == 1 && first["lower/pick-filters"]["calls"] == 1 {
            assert_eq!(
                count(&first, "lower/pick-guards", "arena_nodes_out"),
                count(&first, "lower/pick-filters", "arena_nodes_in"),
                "{model}"
            );
        }
        let log = std::fs::read_to_string(out("a.jsonl")).unwrap();
        if !first
            .keys()
            .any(|phase| phase.starts_with("unions-by-type"))
        {
            let mut entries = BTreeMap::<String, u64>::new();
            for line in log.lines().skip(1) {
                let line: Value = serde_json::from_str(line).unwrap();
                if line["schema"].is_string() {
                    break;
                }
                if let Some(pass) = line["pass"].as_str() {
                    *entries.entry(format!("lower/{pass}")).or_default() += 1;
                }
            }
            for (phase, row) in &first {
                if let Some(rewrites) = row["counts"]["rewrites"].as_u64() {
                    let logged = entries.get(phase).copied().unwrap_or(0);
                    assert_eq!(rewrites, logged, "{model}: {phase}");
                }
            }
        }
        eprintln!("observe profile {model}: {first:?}");
    }
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn check_profile_names_the_engine_phases_and_the_report_does_not_change() {
    let folder = scratch("check");
    for model in MODELS {
        let profile = folder.join("p.json");
        let profile = profile.to_string_lossy().into_owned();
        let log = folder.join("l.jsonl").to_string_lossy().into_owned();
        let plain = talia(&["check", model, "--json", "--workers", "1"]);
        let observed = talia(&[
            "check",
            model,
            "--json",
            "--workers",
            "1",
            "--profile",
            &profile,
            "--emitter-log",
            &log,
        ]);
        assert_eq!(plain.stdout, observed.stdout, "{model}: the report changed");
        assert_eq!(plain.status.code(), observed.status.code());
        let phases = phases(&read_json(Path::new(&profile)), "check");
        for phase in [
            "engine/native-compile",
            "engine/native-search",
            "engine/native-report",
        ] {
            assert!(phases.contains_key(phase), "{model}: no phase {phase}");
        }
        let report: Value = serde_json::from_slice(&plain.stdout).unwrap();
        eprintln!("observe check profile {model}: {phases:?}");
        assert!(report["jobs"].is_array());
        assert!(count(&phases, "engine/native-search", "states") > 0);
    }
    let _ = std::fs::remove_dir_all(&folder);
}
