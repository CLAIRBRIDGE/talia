use crate::support;
use serde::Deserialize;
use serde_json::Value;
use std::{collections::BTreeMap, fs, path::Path, process::Command, time::Instant};

const UPSTREAM: &str = "a997ee6813b7c20951311e3658a8579270d9f306";

const UNVERIFIED_VIEW: [(&str, &str); 4] = [
    (
        "FiniteMonotonic",
        "specifications/FiniteMonotonic/MCDistributedReplicatedLog.cfg",
    ),
    ("ewd998", "specifications/ewd998/EWD998ChanID.cfg"),
    (
        "NanoBlockchain",
        "specifications/NanoBlockchain/MCNanoMedium.cfg",
    ),
    (
        "NanoBlockchain",
        "specifications/NanoBlockchain/MCNanoSmall.cfg",
    ),
];

fn view_problems(id: &str, model: &Model, jobs: &[&Value], code: Option<i32>) -> Vec<String> {
    let listed = UNVERIFIED_VIEW.contains(&(id, model.upstream_config.as_str()));
    let mut problems = Vec::new();
    for job in jobs {
        let property = job["property"].as_str().unwrap_or("<unnamed>");
        let view = &job["view"];
        let conditional = view["conditional"].is_string();
        if listed && (view["state"] != "unknown" || !conditional || view["accepted"] != false) {
            problems.push(format!(
                "{property}: expected a result conditional on an unverified view; got {view}"
            ));
        }
        if !listed && conditional {
            problems.push(format!(
                "{property}: unexpected conditional view mark {view}"
            ));
        }
    }
    if listed && code != Some(1) {
        problems.push(format!(
            "a result conditional on an unverified view must exit 1; got {code:?}"
        ));
    }
    problems
}

#[derive(Deserialize)]
struct Port {
    upstream_commit: String,
    models: Option<Vec<Model>>,
}

#[derive(Deserialize)]
struct Model {
    upstream_config: String,
    entry: Option<String>,
    scenario: Option<String>,
    original_tlc: Original,
    tlc_group: Option<String>,
    tlc_group_reason: Option<String>,
    #[serde(default = "compared")]
    compare: bool,
    compare_reason: Option<String>,
    expected_difference: Option<Difference>,
    #[serde(default)]
    comparison_properties: Vec<String>,
    #[serde(default)]
    properties: Vec<String>,
    #[serde(default)]
    speed_exceptions: BTreeMap<String, String>,
    #[serde(default)]
    stops_at_failure: bool,
    memory_limit_mb: Option<u32>,
    #[serde(default)]
    native_fingerprint: bool,
}

fn compared() -> bool {
    true
}

#[derive(Deserialize)]
struct Original {
    tlc: String,
    verdict: String,
    distinct_states: Option<u64>,
    seconds: f64,
    workers: usize,
}

#[derive(Deserialize)]
struct Difference {
    native: Expected,
    tlc: Expected,
    reason: String,
}

#[derive(Deserialize)]
struct Expected {
    verdict: String,
    distinct_states: u64,
    #[serde(default)]
    violated_properties: Option<Vec<String>>,
}

fn check_model(root: &Path, folder: &Path, model: &Model, engine: &str) -> Result<(), String> {
    let original = &model.original_tlc;
    if !matches!(original.tlc.as_str(), "1.7.4" | "1.8.0")
        || !original.seconds.is_finite()
        || original.seconds < 0.0
        || original.workers == 0
    {
        return Err("invalid original TLC version, time, or worker count".into());
    }
    if original.tlc == "1.8.0"
        && (model.tlc_group.as_deref() != Some("1.8.0")
            || model
                .tlc_group_reason
                .as_deref()
                .is_none_or(|reason| reason.trim().is_empty()))
    {
        return Err("nightly original has no 1.8.0 group or reason".into());
    }
    let baseline = Expected {
        verdict: original.verdict.clone(),
        distinct_states: original
            .distinct_states
            .ok_or("original has no distinct-state count")?,
        violated_properties: None,
    };
    let expected = if let Some(difference) = &model.expected_difference {
        if difference.reason.trim().is_empty() {
            return Err("expected_difference has no reason".into());
        }
        if engine == "native" {
            &difference.native
        } else {
            &difference.tlc
        }
    } else {
        &baseline
    };
    if !matches!(
        expected.verdict.as_str(),
        "holds" | "invariant" | "temporal" | "deadlock"
    ) {
        return Err(format!("invalid expected verdict {}", expected.verdict));
    }
    let scenario = model
        .scenario
        .as_deref()
        .ok_or("compared model has no scenario")?;
    let cutoff_ms = if model.stops_at_failure {
        (2_000.0 * original.seconds).ceil().max(60_000.0) as u64
    } else {
        (5_000.0 * original.seconds).ceil().max(300_000.0) as u64
    };
    let memory_limit = model.memory_limit_mb.unwrap_or(12288).to_string();
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .current_dir(root)
        .arg("check")
        .arg(folder.join(model.entry.as_deref().unwrap_or("model.tal")))
        .args([
            "--scenario",
            scenario,
            "--engine",
            engine,
            "--json",
            "--no-assumption-check",
        ])
        .args(["--memory-limit", &memory_limit])
        .args(["--timeout", &cutoff_ms.div_ceil(1000).to_string()]);
    command.args(["--workers", &original.workers.to_string()]);
    for property in &model.properties {
        command.args(["--property", property]);
    }
    if model.native_fingerprint && engine == "native" {
        command.arg("--fingerprint");
    }
    if !model.stops_at_failure {
        command.args(["--max-millis", &cutoff_ms.to_string()]);
    }
    let started = Instant::now();
    let output = command
        .output()
        .map_err(|error| format!("cannot start Talia: {error}"))?;
    let elapsed = started.elapsed().as_secs_f64();
    let too_slow = !model.stops_at_failure && elapsed > (2.0 * original.seconds).max(60.0);
    if too_slow {
        eprintln!(
            "speed {} [{engine}]: {elapsed:.1} s, stored TLC {} s",
            model.upstream_config, original.seconds
        );
    }
    let report: Value = serde_json::from_slice(&output.stdout).map_err(|error| {
        let diagnostics = String::from_utf8_lossy(&output.stderr);
        format!(
            "invalid Talia JSON ({error}); exit {}; {}",
            output.status,
            diagnostics.chars().take(1500).collect::<String>()
        )
    })?;
    if report["format"] != "talia-check-v1" {
        return Err("unexpected Talia report format".into());
    }
    let jobs = report["jobs"].as_array().ok_or("report has no jobs")?;
    let selected: Vec<_> = jobs
        .iter()
        .filter(|job| !(job["actual"] == "NotChecked" && job["reason"] == "not selected"))
        .collect();
    if selected.is_empty() {
        return Err("report has no selected jobs".into());
    }
    let reached = |job: &&Value| {
        job["incomplete"]["states"]
            .as_u64()
            .or_else(|| job["states"].as_u64())
    };
    if model.stops_at_failure {
        return check_stops_at_failure(model, expected, engine, &selected);
    }
    let states = selected
        .iter()
        .filter(|job| job["property"] == "<structural>")
        .find_map(reached)
        .or_else(|| selected.iter().filter_map(reached).max());
    let viewed = selected.clone();
    let mut verdict = "holds";
    let mut stopped = false;
    let mut violations = Vec::new();
    let mut problems = Vec::new();
    for job in selected {
        let property = job["property"].as_str().unwrap_or("<unnamed>");
        if job["scenario"] != scenario || job["engine"] != engine {
            problems.push(format!("{property}: wrong scenario or engine"));
        }
        if !job["incomplete"].is_null() || job["actual"] == "Timeout" {
            problems.push(format!(
                "{property}: no result at the limit ({} s); states reached {}",
                cutoff_ms as f64 / 1000.0,
                reached(&job)
                    .or(states)
                    .map_or("unknown".into(), |n| n.to_string())
            ));
            stopped = true;
            continue;
        }
        match job["actual"].as_str() {
            Some("Holds") => {}
            Some("Counterexample") => {
                if verdict != "deadlock" {
                    verdict = "violates";
                }
                violations.push(property.to_string());
            }
            Some("Deadlock") => {
                verdict = "deadlock";
            }
            actual => problems.push(format!("{property}: {actual:?}: {}", job["error"])),
        }
    }
    if too_slow && !model.speed_exceptions.contains_key(engine) {
        problems.push(format!(
            "{elapsed:.1} s is over 2x the stored TLC time of {} s",
            original.seconds
        ));
    }
    if stopped {
        verdict = "stopped";
    }
    violations.sort();
    violations.dedup();
    let mut expected_violations = expected
        .violated_properties
        .as_ref()
        .unwrap_or(&model.comparison_properties)
        .clone();
    expected_violations.sort();
    if !stopped && violations != expected_violations {
        problems.push(format!(
            "expected violated properties {expected_violations:?}; got {violations:?}"
        ));
    }
    let expected_verdict = match expected.verdict.as_str() {
        "invariant" | "temporal" => "violates",
        value => value,
    };
    if verdict != expected_verdict || states != Some(expected.distinct_states) {
        problems.push(format!(
            "expected {} / {} distinct states; got {verdict} / {states:?}",
            expected.verdict, expected.distinct_states
        ));
    }
    if !matches!(output.status.code(), Some(0 | 1)) {
        problems.push(format!("Talia exited {}", output.status));
    }
    let id = folder.file_name().unwrap_or_default().to_string_lossy();
    problems.extend(view_problems(&id, model, &viewed, output.status.code()));
    problems.sort();
    problems.dedup();
    if problems.is_empty() {
        Ok(())
    } else {
        Err(problems.join("; "))
    }
}

fn check_stops_at_failure(
    model: &Model,
    expected: &Expected,
    engine: &str,
    jobs: &[&Value],
) -> Result<(), String> {
    let failures: Vec<&&Value> = jobs
        .iter()
        .filter(|job| matches!(job["actual"].as_str(), Some("Counterexample" | "Deadlock")))
        .collect();
    let wanted = if expected.verdict == "deadlock" {
        "Deadlock"
    } else {
        "Counterexample"
    };
    let found: Vec<&&Value> = failures
        .iter()
        .copied()
        .filter(|job| {
            job["actual"] == wanted
                && (wanted == "Deadlock"
                    || model
                        .comparison_properties
                        .iter()
                        .any(|property| job["property"] == property.as_str()))
        })
        .collect();
    if found.is_empty() {
        return Err(format!(
            "expected {} on {:?}; got no such result",
            expected.verdict, model.comparison_properties
        ));
    }
    if engine == "tlc" {
        let states = found.iter().filter_map(|job| job["states"].as_u64()).max();
        if states != Some(expected.distinct_states) {
            return Err(format!(
                "expected {} at {} distinct states; got {states:?}",
                expected.verdict, expected.distinct_states
            ));
        }
    }
    Ok(())
}

#[test]
#[ignore = "The full ports parity run: runs native and TLC for every compared model and takes a long time"]
fn original_tlc_parity() {
    if support::skip_without(
        "Java/TLC",
        talia::trace::discover().is_ok(),
        "original_tlc_parity",
    ) {
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let ports = root.join("examples/public/ports");
    let mut folders: Vec<_> = fs::read_dir(&ports)
        .expect("ports directory")
        .map(|entry| entry.expect("port directory").path())
        .filter(|folder| folder.join("port.json").is_file())
        .collect();
    folders.sort();
    if let Ok(only) = std::env::var("TALIA_PORTS_ONLY") {
        let only: Vec<&str> = only.split(',').collect();
        folders.retain(|folder| {
            only.contains(&folder.file_name().unwrap().to_string_lossy().as_ref())
        });
    }
    let mut failures = Vec::new();
    let mut compared = 0;
    let mut skipped = 0;
    let mut passed = 0;
    for folder in folders {
        let id = folder.file_name().unwrap().to_string_lossy();
        let parsed = fs::read(folder.join("port.json"))
            .map_err(|e| e.to_string())
            .and_then(|bytes| serde_json::from_slice::<Port>(&bytes).map_err(|e| e.to_string()));
        let port = match parsed {
            Ok(port) => port,
            Err(error) => {
                failures.push(format!("{id}: {error}"));
                continue;
            }
        };
        if port.upstream_commit != UPSTREAM {
            failures.push(format!(
                "{id}: unexpected upstream commit {}",
                port.upstream_commit
            ));
            continue;
        }
        let Some(models) = port.models else {
            if !matches!(
                id.as_ref(),
                "DieHard" | "MissionariesAndCannibals" | "Paxos"
            ) {
                failures.push(format!("{id}: missing models list"));
            }
            continue;
        };
        if models.is_empty() {
            failures.push(format!("{id}: empty models list"));
        }
        for model in models {
            if !model.compare {
                skipped += 1;
                if model
                    .compare_reason
                    .as_deref()
                    .is_none_or(|r| r.trim().is_empty())
                {
                    failures.push(format!(
                        "{id}/{}: compare=false without reason",
                        model.upstream_config
                    ));
                }
                continue;
            }
            compared += 1;
            let mut model_passed = true;
            for engine in ["native", "tlc"] {
                if let Err(error) = check_model(root, &folder, &model, engine) {
                    failures.push(format!(
                        "{id}/{} [{} / {engine}]: {error}",
                        model.upstream_config,
                        model.scenario.as_deref().unwrap_or("<none>")
                    ));
                    model_passed = false;
                }
            }
            if model_passed {
                passed += 1;
            }
            eprintln!(
                "port {id}/{}: {}",
                model.upstream_config,
                if model_passed { "pass" } else { "FAIL" }
            );
        }
    }
    if compared == 0 {
        failures.push("no models compared".into());
    }
    eprintln!(
        "Ports parity: {compared} compared, {passed} passed, {} failed, {skipped} skipped",
        compared - passed
    );
    assert!(
        failures.is_empty(),
        "Ports parity failures ({}):\n{}",
        failures.len(),
        failures.join("\n")
    );
}
