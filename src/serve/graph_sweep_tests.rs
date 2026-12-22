use super::tests::ask;
use super::*;
use serde_json::{Value, json};
use std::collections::BTreeMap;

fn spec_files(root: &str, found: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(root).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            spec_files(path.to_str().unwrap(), found);
        } else if path.extension().is_some_and(|extension| extension == "tal")
            && std::fs::read_to_string(&path)
                .unwrap()
                .lines()
                .any(|line| line.starts_with("spec "))
        {
            found.push(path);
        }
    }
}

#[derive(Default)]
struct Sweep {
    faults: Vec<String>,
    tally: BTreeMap<String, usize>,
}

fn same_action(edge: &str, step: &str) -> bool {
    edge == step || edge.ends_with(&format!(".{step}")) || step.ends_with(&format!(".{edge}"))
}

fn key_text(key: &Value) -> Vec<String> {
    match key {
        Value::Number(number) => vec![number.to_string()],
        Value::String(text) => vec![text.clone(), format!("{text:?}")],
        Value::Bool(value) => vec![if *value { "True" } else { "False" }.into()],
        Value::Object(object)
            if object
                .get("fields")
                .is_some_and(|fields| fields == &json!({})) =>
        {
            vec![object["record"].as_str().unwrap_or_default().to_owned()]
        }
        _ => Vec::new(),
    }
}

fn apply(known: &mut BTreeMap<String, Value>, path: &str, after: &Value) -> bool {
    let Some((root, rest)) = path.split_once('[') else {
        known.insert(path.to_owned(), after.clone());
        return true;
    };
    let mut keys = Vec::new();
    let mut depth = 1;
    let mut key = String::new();
    for ch in rest.chars() {
        match ch {
            '[' if depth == 0 => depth = 1,
            '[' => {
                depth += 1;
                key.push(ch);
            }
            ']' if depth == 1 => {
                depth = 0;
                keys.push(std::mem::take(&mut key));
            }
            ']' => {
                depth -= 1;
                key.push(ch);
            }
            _ if depth > 0 => key.push(ch),
            _ => return false,
        }
    }
    let Some(mut value) = known.get_mut(root) else {
        return false;
    };
    for (at, key) in keys.iter().enumerate() {
        let Some(entries) = value.get_mut("map").and_then(Value::as_array_mut) else {
            return false;
        };
        let Some(entry) = entries
            .iter_mut()
            .find(|entry| key_text(&entry["key"]).contains(key))
        else {
            return false;
        };
        if at + 1 == keys.len() {
            entry["value"] = after.clone();
            return true;
        }
        value = &mut entry["value"];
    }
    false
}

fn check_trace(place: &str, answer: &Value, job: &Value, trace: &Value, sweep: &mut Sweep) {
    let ids = trace["states"].as_array().unwrap();
    let steps = job["trace"]["steps"].as_array().unwrap();
    if ids.len() != steps.len() {
        sweep.faults.push(format!(
            "{place}: {} ids for {} steps",
            ids.len(),
            steps.len()
        ));
        return;
    }
    if ids[..ids.len() - 1].iter().any(Value::is_null) {
        sweep
            .faults
            .push(format!("{place}: a null id before the last step {ids:?}"));
        return;
    }
    let state = |id: &Value| &answer["states"][id.as_u64().unwrap() as usize];
    if !ids[0].is_null() && state(&ids[0])["initial"] != true {
        sweep
            .faults
            .push(format!("{place}: the first state is not initial"));
    }
    let edges = answer["edges"].as_array().unwrap();
    let mut known = BTreeMap::<String, Value>::new();
    for (at, (id, step)) in ids.iter().zip(steps).enumerate() {
        for change in step["changes"].as_array().unwrap() {
            let path = change["path"].as_str().unwrap();
            if !apply(&mut known, path, &change["after"]) {
                let root = path.split('[').next().unwrap();
                known.remove(root);
                *sweep.tally.entry("change not applied".into()).or_default() += 1;
            } else if path.contains('[') {
                *sweep
                    .tally
                    .entry("nested change applied".into())
                    .or_default() += 1;
            }
        }
        let action = step["action"]["name"].as_str().unwrap();
        if id.is_null() {
            *sweep.tally.entry("last id null".into()).or_default() += 1;
            let reached = edges.iter().any(|edge| {
                edge[0] == ids[at - 1]
                    && same_action(edge[2].as_str().unwrap(), action)
                    && known.iter().all(|(name, value)| {
                        &answer["states"][edge[1].as_u64().unwrap() as usize]["values"][name]
                            == value
                    })
            });
            if reached {
                sweep.faults.push(format!(
                    "{place}: the last state is null, but the graph has an edge {action} to it"
                ));
            }
            continue;
        }
        let values = &state(id)["values"];
        for (name, value) in &known {
            if &values[name] != value {
                sweep.faults.push(format!(
                    "{place}: step {at}: {name} is {} in the graph, {value} in the trace",
                    values[name]
                ));
            }
        }
        if at > 0 {
            let linked = (action == "stutter" && ids[at - 1] == *id)
                || edges.iter().any(|edge| {
                    edge[0] == ids[at - 1]
                        && edge[1] == *id
                        && same_action(edge[2].as_str().unwrap(), action)
                });
            if !linked {
                sweep.faults.push(format!(
                    "{place}: step {at} ({action}) is no edge from {} to {id}",
                    ids[at - 1]
                ));
            }
        }
    }
    if let Some(start) = trace["loop"].as_u64() {
        if ids.last() != Some(&ids[start as usize]) {
            sweep.faults.push(format!(
                "{place}: the lasso does not end at its loop state {ids:?}"
            ));
        }
        *sweep.tally.entry("lasso".into()).or_default() += 1;
    }
    *sweep.tally.entry("trace".into()).or_default() += 1;
}

fn sweep_file(file: &std::path::Path) -> Sweep {
    let mut sweep = Sweep::default();
    let cache = RevisionCache::new(vec![file.to_path_buf()]);
    let model = serde_json::from_str::<Value>(&cache.snapshot().model_json()).unwrap();
    let scenarios = model["scenarios"].as_array().cloned().unwrap_or_default();
    let unrun = model["unrun_scenarios"]
        .as_array()
        .cloned()
        .unwrap_or_default();
    let limits = (Duration::from_secs(5), Some(1024));
    for scenario in scenarios
        .iter()
        .filter(|scenario| !unrun.contains(scenario))
    {
        let kept = KeptResults::default();
        let body = json!({"graph": true, "graph_on_server": true, "scenario": [scenario]});
        let (status, report) = check_json_limited(
            &cache,
            &kept,
            &body.to_string(),
            Engine::Native,
            limits,
            Asker::Page,
        );
        if status == 422 && report.contains("\"stage\":\"compile\"") {
            *sweep.tally.entry("does not compile".into()).or_default() += 1;
            continue;
        }
        if status != 200 {
            sweep.faults.push(format!(
                "{} {scenario}: check {status}: {report}",
                file.display()
            ));
            continue;
        }
        let report = serde_json::from_str::<Value>(&report).unwrap();
        let (status, answer) = ask(&cache, &kept, json!({"scenario": [scenario]}));
        let place = format!("{} {scenario}", file.display());
        if status != 200 {
            sweep.faults.push(format!("{place}: {status} {answer}"));
            continue;
        }
        if let Some(reason) = answer["omitted"].as_str() {
            *sweep.tally.entry(reason.to_owned()).or_default() += 1;
            continue;
        }
        *sweep.tally.entry("graph".into()).or_default() += 1;
        for omitted in answer["traces_omitted"].as_array().into_iter().flatten() {
            let reason = omitted["reason"].as_str().unwrap();
            *sweep.tally.entry(format!("trace {reason}")).or_default() += 1;
            if reason != "reduced" {
                sweep.faults.push(format!("{place}: {omitted}"));
            }
        }
        for trace in answer["traces"].as_array().into_iter().flatten() {
            let place = format!("{place} {}", trace["job"]);
            let Some(job) = report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .find(|job| job["property"] == trace["job"] && job["trace"].is_object())
            else {
                sweep.faults.push(format!(
                    "{place}: no job of the check answer has this trace"
                ));
                continue;
            };
            check_trace(&place, &answer, job, trace, &mut sweep);
        }
    }
    sweep
}

#[test]
fn every_trace_of_a_kept_graph_is_a_path_of_the_graph() {
    let mut files = Vec::new();
    spec_files("tests/fixtures", &mut files);
    spec_files("examples", &mut files);
    files.sort();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let results = std::sync::Mutex::new(Sweep::default());
    std::thread::scope(|scope| {
        for _ in 0..6 {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(file) = files.get(index) else { break };
                    let found = sweep_file(file);
                    let mut results = results.lock().unwrap();
                    results.faults.extend(found.faults);
                    for (reason, count) in found.tally {
                        *results.tally.entry(reason).or_default() += count;
                    }
                }
            });
        }
    });
    let Sweep { faults, tally } = results.into_inner().unwrap();
    eprintln!("graph sweep of {} files: {tally:?}", files.len());
    assert!(
        tally.get("trace").is_some_and(|traces| *traces >= 600),
        "{tally:?}"
    );
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}
