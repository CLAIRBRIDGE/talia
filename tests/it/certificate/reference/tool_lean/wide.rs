use super::*;

const FLOOR_FIXTURES: usize = 3;

pub(in crate::certificate::reference) fn shape_of(body: &str) -> &'static str {
    let body = body.split_whitespace().collect::<Vec<_>>().join(" ");
    let body = body.trim_start_matches("{ ");
    if body.starts_with("always { eventually {") {
        "always eventually step"
    } else if body.starts_with("eventually { always {") {
        "eventually always step"
    } else if body.starts_with("always {") && body.contains("=> eventually {") {
        "leads-to"
    } else if body.starts_with("always {") {
        "always"
    } else if body.starts_with("eventually {") {
        "eventually"
    } else {
        "other"
    }
}

pub(in crate::certificate::reference) fn temporal_jobs(text: &str) -> Vec<(String, &'static str)> {
    text.lines()
        .filter_map(|line| line.strip_prefix("temporal "))
        .map(|rest| {
            let (name, body) = rest.split_once(' ').unwrap();
            (name.to_string(), shape_of(body))
        })
        .collect()
}

fn fixtures() -> Vec<PathBuf> {
    let mut found: Vec<PathBuf> = std::fs::read_dir(WIDE_FOLDER)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| {
            path.extension().is_some_and(|extension| extension == "tal")
                && path
                    .file_name()
                    .is_some_and(|name| name.to_string_lossy().starts_with("lean_"))
        })
        .collect();
    found.sort();
    found
}

fn route_and_moves(events: &[Value]) -> (usize, usize, usize) {
    let routes: Vec<&Value> = events
        .iter()
        .filter(|event| event["event"] == "search_route")
        .collect();
    let worker = routes
        .iter()
        .filter(|event| event["route"] == "worker")
        .count();
    let wide = events
        .iter()
        .filter(|event| event["event"] == "seen_move" && event["rule"] == "wide")
        .count();
    (routes.len(), worker, wide)
}

fn logged_report(
    model: &Path,
    workers: usize,
    log: &Path,
    sorted: bool,
) -> Result<(Value, Vec<Value>), String> {
    let _ = std::fs::remove_file(log);
    let workers = workers.to_string();
    let log_text = log.display().to_string();
    let mut args = vec![
        "--engine",
        "native",
        "--workers",
        &workers,
        "--engine-log",
        &log_text,
        "--engine-log-counters",
    ];
    if sorted {
        args.extend(["--disable-opt", "edge-ids-at-once"]);
    }
    let report = talia_report_with(model, &args)?;
    let events = std::fs::read_to_string(log)
        .unwrap_or_default()
        .lines()
        .filter_map(|line| serde_json::from_str(line).ok())
        .collect();
    Ok((report, events))
}

#[test]
fn the_wide_fixtures_are_compared_with_the_reference_at_one_and_four_workers() {
    let Some(bin) = reference_for("the_wide_fixtures_are_compared_with_the_reference") else {
        return;
    };
    let models = fixtures();
    assert!(
        models.len() >= FLOOR_FIXTURES,
        "the wide fixtures: {} < {FLOOR_FIXTURES}: {models:?}",
        models.len()
    );
    let folder = out_folder("wide");
    let mut shapes: std::collections::BTreeSet<&'static str> = Default::default();
    let mut covered = 0;
    let mut expected_covered = 0;
    for model in &models {
        let name = model.display().to_string();
        let text = std::fs::read_to_string(model).unwrap();
        let reference = run_reference(&bin, model);
        assert!(
            reference.failed.is_none() && reference.all.is_none(),
            "{name}: the reference gives no result: {:?} {:?}",
            reference.failed,
            reference.all
        );
        assert!(
            !reference.pairs.is_empty(),
            "{name}: no pair (spec, scenario)"
        );
        let temporal = temporal_jobs(&text);
        assert!(
            temporal.len() >= 5,
            "{name}: {} temporal jobs",
            temporal.len()
        );
        let expects = Expects {
            plain: expected_names(&text),
            by_spec: expected_by_spec(&text),
        };
        for (workers, sorted) in [(1, true), (4, true), (1, false), (4, false)] {
            let route = if sorted { "sorted" } else { "at-once" };
            let log = folder.join(format!(
                "{}-{workers}-{route}.jsonl",
                model.file_stem().unwrap().to_string_lossy()
            ));
            let (report, events) = logged_report(model, workers, &log, sorted)
                .unwrap_or_else(|why| panic!("{name}, {workers} workers, {route}: {why}"));
            let run = format!("{name}, {workers} workers, {route}");

            let mut compared = Events::new();
            compare_jobs(&name, &reference, &report, &expects, &mut compared);
            let bad: Vec<&(String, String)> = compared
                .iter()
                .filter(|(category, _)| {
                    category.chars().next().is_some_and(char::is_uppercase)
                        || category.starts_with("job out of coverage")
                        || category.starts_with("known difference")
                        || category.starts_with("job where talia gives no verdict")
                })
                .collect();
            assert!(bad.is_empty(), "{run}: {bad:#?}");

            let (routes, worker, wide) = route_and_moves(&events);
            assert!(
                routes > 0 && routes == worker,
                "{run}: routes {routes}, worker {worker}"
            );
            if workers == 1 || !sorted {
                assert_eq!(
                    wide, 0,
                    "{run}: one worker, or the at-once route, never leaves the memory phase"
                );
            } else {
                assert_eq!(
                    wide, routes,
                    "{run}: one move by the rule wide for each search"
                );
            }

            for job in report["jobs"].as_array().unwrap() {
                let property = job["property"].as_str().unwrap();
                if let (Some(states), Some(wanted)) = (job["states"].as_u64(), reference.states) {
                    assert_eq!(states, wanted, "{run}: {property}: states");
                }
                let Some((_, shape)) = temporal.iter().find(|(job, _)| job == property) else {
                    continue;
                };
                covered += 1;
                shapes.insert(shape);
                if job["actual"] == "Counterexample" {
                    let replay = &job["replay"];
                    for part in ["checked", "path", "property", "fairness"] {
                        assert_eq!(replay[part], true, "{run}: {property}: replay {replay}");
                    }
                }
            }
            expected_covered += temporal.len() * reference.pairs.len();
        }
    }
    assert_eq!(
        covered, expected_covered,
        "temporal jobs compared: every temporal job of every spec, at 1 and 4 workers"
    );
    let all: std::collections::BTreeSet<&str> = [
        "always eventually step",
        "eventually always step",
        "leads-to",
        "always",
        "eventually",
    ]
    .into();
    assert_eq!(
        shapes
            .iter()
            .copied()
            .collect::<std::collections::BTreeSet<_>>(),
        all,
        "the five shapes of the reference"
    );
    eprintln!(
        "wide fixtures: {} models, {covered} temporal jobs compared (1 and 4 workers, both routes), shapes {shapes:?}",
        models.len()
    );
}
