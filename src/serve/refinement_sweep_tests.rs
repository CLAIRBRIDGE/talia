use super::tests::ask;
use super::*;
use serde_json::{Value, json};
use std::collections::BTreeMap;

fn refines_files(root: &str, found: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(root).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            refines_files(path.to_str().unwrap(), found);
        } else if path.extension().is_some_and(|extension| extension == "tal")
            && std::fs::read_to_string(&path)
                .unwrap()
                .lines()
                .any(|line| line.trim_start().starts_with("refines "))
        {
            found.push(path);
        }
    }
}

type Place = (String, String, String);

const KNOWN_UNCOVERED: &[(&str, &str, &str, &str)] = &[
    (
        "examples/public/ports/ewd998/ewd998_pcal.tal",
        "ewd998_pcal",
        "abstract",
        "its check stops at the sweep limits of 10 s and 2,048 MB",
    ),
    (
        "examples/public/ports/ewd998/mc_ewd998.tal",
        "ewd998",
        "td",
        "its check stops at the sweep limits of 10 s and 2,048 MB",
    ),
    (
        "examples/public/ports/ewd998/mc_ewd998_chan.tal",
        "ewd998_chan",
        "abstract",
        "its check stops at the sweep limits of 10 s and 2,048 MB",
    ),
    (
        "examples/public/ports/ewd998/mc_smoke_ewd998.tal",
        "smoke_ewd998",
        "td",
        "its check stops at the sweep limits of 10 s and 2,048 MB",
    ),
    (
        "tests/fixtures/meaning/mapped_range/model.tal",
        "main",
        "sq",
        "its check is a ToolError by design: a value outside its declared range",
    ),
    (
        "tests/fixtures/meaning/mapped_range_key/model.tal",
        "main",
        "abstract",
        "its check is a ToolError by design: a value outside its declared range",
    ),
    (
        "tests/fixtures/meaning/mapped_range_map/model.tal",
        "main",
        "abstract",
        "its check is a ToolError by design: a value outside its declared range",
    ),
    (
        "tests/fixtures/symbolic/map_equality_estimate/s290/main.tal",
        "main",
        "a",
        "its check is a ToolError by design: a value outside its declared range",
    ),
];

fn agrees(place: &str, answer: &Value, job: &Value, faults: &mut Vec<String>) {
    let groups = answer["groups"].as_array().unwrap();
    let grouped = groups
        .iter()
        .map(|group| group["count"].as_u64().unwrap())
        .sum::<u64>();
    let lost = answer["no_value"].as_array().unwrap().len() as u64;
    if lost != 0 {
        faults.push(format!("{place}: no value {}", answer["no_value"]));
    }
    if answer["errors"] != json!([]) {
        faults.push(format!("{place}: errors {}", answer["errors"]));
    }
    if grouped + lost != answer["state_count"].as_u64().unwrap()
        || Some(answer["state_count"].as_u64().unwrap()) != job["states"].as_u64()
    {
        faults.push(format!(
            "{place}: groups {grouped} + {lost}, graph {}, job {}",
            answer["state_count"], job["states"]
        ));
    }
    let crossing = answer["crossing"].as_array().unwrap();
    let wrong_step = crossing
        .iter()
        .any(|entry| entry["reference_step"] == false);
    let wrong_start = groups.iter().any(|group| group["initial_failed"] != 0);
    let holds = job["actual"] == "Holds";
    if holds == (wrong_step || wrong_start) || (!holds && job["actual"] != "Counterexample") {
        faults.push(format!(
            "{place}: job {} with wrong step {wrong_step}, wrong start {wrong_start}",
            job["actual"]
        ));
    }
    if let Some(index) = answer["violation"]["crossing"].as_u64()
        && crossing[index as usize]["reference_step"] != false
    {
        faults.push(format!("{place}: the violation is a reference step"));
    }
    if job["actual"] == "Counterexample"
        && answer.get("violation").is_some()
        && answer["violation"]["crossing"].is_null()
    {
        faults.push(format!(
            "{place}: the violation is no crossing {}",
            answer["violation"]
        ));
    }
}

struct Sweep {
    faults: Vec<String>,
    tally: BTreeMap<String, usize>,
    uncovered: BTreeMap<Place, String>,
}

fn sweep_file(file: &std::path::Path) -> Sweep {
    let mut sweep = Sweep {
        faults: Vec::new(),
        tally: BTreeMap::new(),
        uncovered: BTreeMap::new(),
    };
    let cache = RevisionCache::new(vec![file.to_path_buf()]);
    let model = serde_json::from_str::<Value>(&cache.snapshot().model_json()).unwrap();
    let clauses = model["refines"].as_array().cloned().unwrap_or_default();
    let scenarios = model["scenarios"].as_array().cloned().unwrap_or_default();
    let specs = std::fs::read_to_string(file)
        .unwrap()
        .lines()
        .filter(|line| line.starts_with("spec "))
        .count();
    let limits = (Duration::from_secs(10), Some(2048));
    let name = file.display().to_string();
    for scenario in &scenarios {
        for clause in &clauses {
            let place = (
                name.clone(),
                scenario.as_str().unwrap().to_owned(),
                clause["instance"].as_str().unwrap().to_owned(),
            );
            let text = format!("{} {} {}", place.0, place.1, place.2);
            let kept = KeptResults::default();
            let select = json!({"scenario": [scenario], "property": [clause["job"]]});
            let mut body = select.clone();
            body["graph"] = json!(true);
            let (status, report) = check_json_limited(
                &cache,
                &kept,
                &body.to_string(),
                Engine::Native,
                limits,
                Asker::Page,
            );
            if status == 422 && report.contains("matched zero jobs") {
                continue;
            }
            if status != 200 {
                sweep.uncovered.insert(place, format!("check {status}"));
                continue;
            }
            let report = serde_json::from_str::<Value>(&report).unwrap();
            let Some(job) =
                report["jobs"].as_array().unwrap().iter().find(|job| {
                    job["property"] == clause["job"] && job["reason"] != "not selected"
                })
            else {
                continue;
            };
            let mut request = select;
            request["instance"] = clause["instance"].clone();
            let (status, answer) = ask(&cache, &kept, request);
            if status != 200 || answer.get("error").is_some() {
                sweep.faults.push(format!("{text}: {status} {answer}"));
                continue;
            }
            match answer["omitted"].as_str() {
                Some("not_run") => {
                    sweep
                        .uncovered
                        .insert(place, format!("not_run: {}", job["actual"]));
                }
                Some(reason) => *sweep.tally.entry(reason.to_owned()).or_default() += 1,
                None => {
                    *sweep.tally.entry("view".into()).or_default() += 1;
                    agrees(&text, &answer, job, &mut sweep.faults);
                }
            }
        }
        if specs > 1 {
            let kept = KeptResults::default();
            let body = json!({"graph": true, "scenario": [scenario]}).to_string();
            let (status, report) =
                check_json_limited(&cache, &kept, &body, Engine::Native, limits, Asker::Page);
            if status != 200 {
                continue;
            }
            let report = serde_json::from_str::<Value>(&report).unwrap();
            for clause in &clauses {
                let Some(job) = report["jobs"].as_array().unwrap().iter().find(|job| {
                    job["property"] == clause["job"] && job["reason"] != "not selected"
                }) else {
                    continue;
                };
                let request = json!({"instance": clause["instance"], "scenario": [scenario]});
                let (_, answer) = ask(&cache, &kept, request);
                let text = format!("{name} {scenario} {} (whole scenario)", clause["instance"]);
                match answer["omitted"].as_str() {
                    Some(reason) => {
                        *sweep.tally.entry(format!("whole: {reason}")).or_default() += 1
                    }
                    None => {
                        *sweep.tally.entry("whole: view".into()).or_default() += 1;
                        agrees(&text, &answer, job, &mut sweep.faults);
                    }
                }
            }
        }
    }
    sweep
}

#[test]
fn every_view_of_the_fixtures_agrees_with_the_verdict_of_its_job() {
    let mut files = Vec::new();
    refines_files("tests/fixtures", &mut files);
    refines_files("examples", &mut files);
    files.sort();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let results = std::sync::Mutex::new(Sweep {
        faults: Vec::new(),
        tally: BTreeMap::new(),
        uncovered: BTreeMap::new(),
    });
    let cpus = std::thread::available_parallelism().map_or(1, usize::from);
    let concurrent_fixtures = (cpus / 2).clamp(1, 4);
    std::thread::scope(|scope| {
        for _ in 0..concurrent_fixtures {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(file) = files.get(index) else { break };
                    let found = sweep_file(file);
                    let mut results = results.lock().unwrap();
                    results.faults.extend(found.faults);
                    results.uncovered.extend(found.uncovered);
                    for (reason, count) in found.tally {
                        *results.tally.entry(reason).or_default() += count;
                    }
                }
            });
        }
    });
    let Sweep {
        mut faults,
        tally,
        uncovered,
    } = results.into_inner().unwrap();
    let known = KNOWN_UNCOVERED
        .iter()
        .map(|(file, scenario, instance, _)| {
            (
                (*file).to_owned(),
                (*scenario).to_owned(),
                (*instance).to_owned(),
            )
        })
        .collect::<std::collections::BTreeSet<_>>();
    for (place, reason) in &uncovered {
        if !known.contains(place) {
            faults.push(format!("not covered and not known: {place:?}: {reason}"));
        }
    }
    for (file, scenario, instance, reason) in KNOWN_UNCOVERED {
        let place = (
            (*file).to_owned(),
            (*scenario).to_owned(),
            (*instance).to_owned(),
        );
        if reason.contains("by design") && !uncovered.contains_key(&place) {
            faults.push(format!("known as not covered, but covered now: {place:?}"));
        }
    }
    eprintln!("refinement views of {} files: {tally:?}", files.len());
    assert!(
        tally.get("view").is_some_and(|views| *views > 40),
        "{tally:?}"
    );
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}
