use super::{parallel, results, run, run_with};
use serde_json::Value;

const FIXTURES: &[&str] = &[
    "tests/fixtures/liveness/constraint.tal",
    "tests/fixtures/liveness/fair-constraint-boundary.tal",
    "tests/fixtures/liveness/fair-wrapper.tal",
    "tests/fixtures/liveness/generated_false_implication.tal",
    "tests/fixtures/liveness/ring.tal",
    "tests/fixtures/liveness/strong_frame.tal",
    "tests/fixtures/liveness/view-step-successor.tal",
    "tests/fixtures/liveness/refine-view/refine_view.tal",
    "tests/fixtures/liveness/nested_search.tal",
    "tests/fixtures/liveness/nested_trigger.tal",
    "tests/fixtures/liveness/lasso_answer.tal",
    "tests/fixtures/temporal_steps/symmetric.tal",
    "tests/fixtures/contracts/allow_stuttering.tal",
    "tests/fixtures/contracts/env_fairness.tal",
    "tests/fixtures/contracts/fair_instance_choice.tal",
    "tests/fixtures/contracts/fairness_report.tal",
    "tests/fixtures/contracts/fairness_scope.tal",
    "tests/fixtures/contracts/strong_fairness.tal",
    "tests/fixtures/contracts/temporal_equality.tal",
    "tests/fixtures/correctness/c27_fair_abstract.tal",
    "tests/fixtures/correctness/c27-fair-holds.tal",
    "tests/fixtures/correctness/c27-fair.tal",
    "tests/fixtures/correctness/c28.tal",
    "tests/fixtures/enabled/coffee-can.tal",
    "tests/fixtures/enabled/spanning-tree.tal",
    "tests/fixtures/fair_ctor/explicit.tal",
    "tests/fixtures/fair_ctor/no_fair.tal",
    "tests/fixtures/fair_ctor/record.tal",
    "tests/fixtures/fair_ctor/tuple.tal",
    "tests/fixtures/fair_matrix/outer_guard_plain/inline.tal",
    "tests/fixtures/fair_matrix/outer_guard_plain/model.tal",
    "tests/fixtures/fair_matrix/outer_guard_plain/nofair.tal",
    "tests/fixtures/meaning/stopped_action.tal",
    "tests/fixtures/meaning/stopped_always.tal",
    "tests/fixtures/meaning/stopped_fair.tal",
    "tests/fixtures/meaning/stopped_initial.tal",
    "tests/fixtures/parity/native-symmetry-stutter.tal",
    "tests/fixtures/parity/p7-guarded-fairness.tal",
    "tests/fixtures/step_reads/temporal.tal",
    "tests/fixtures/step_reads/temporal_twin.tal",
    "tests/fixtures/symmetry/paxos-shaped.tal",
    "tests/fixtures/symmetry/temporal-fairness.tal",
    "tests/fixtures/search-dedupe/layers.tal",
    "tests/fixtures/search-dedupe/ring.tal",
    "tests/fixtures/integration/temporal_property_alias.tal",
    "tests/fixtures/integration/handshake-unguarded.tal",
    "tests/fixtures/process/chang_roberts.tal",
    "tests/fixtures/process/dining_philosophers_pcal.tal",
    "tests/fixtures/level_disk/grid.tal",
];

fn assert_lasso_replay(report: &Value) {
    for job in report["jobs"].as_array().unwrap() {
        if job["actual"] != "Counterexample" || job["trace"]["end"].is_null() {
            continue;
        }
        let mark = &job["replay"];
        assert_eq!(mark["path"], true, "{job}");
        if mark["not_checked"].is_string() {
            assert!(mark["property"].is_null(), "{job}");
        } else {
            assert_eq!(mark["checked"], true, "{job}");
            assert_eq!(mark["property"], true, "{job}");
            assert_eq!(mark["fairness"], true, "{job}");
        }
    }
}

#[test]
fn temporal_replay_paged_search() {
    let folder = std::env::temp_dir().join(format!("talia-replay-pages-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let mut paged = false;
    for model in [
        "tests/fixtures/liveness/ring.tal",
        "tests/fixtures/liveness/lasso_answer.tal",
    ] {
        let log = folder.join(model.replace('/', "_") + ".jsonl");
        let log_text = log.to_string_lossy();
        let (code, report) = run_with(
            model,
            &[
                "--engine",
                "native",
                "--workers",
                "1",
                "--engine-log",
                &log_text,
            ],
            &[("TALIA_LIVENESS_STACK_BYTES", "64")],
        );
        assert_eq!(code, Some(0), "{report}");
        assert_lasso_replay(&report);
        assert!(
            report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .any(|job| job["actual"] == "Counterexample")
        );
        paged |= std::fs::read_to_string(log)
            .unwrap()
            .lines()
            .filter_map(|line| serde_json::from_str::<Value>(line).ok())
            .any(|event| {
                event["event"] == "liveness_search"
                    && event["pages_written"].as_u64().is_some_and(|n| n > 0)
            });
    }
    std::fs::remove_dir_all(folder).unwrap();
    assert!(paged, "no search stack was paged");
}

fn trace_kinds(result: &Value) -> Vec<String> {
    result["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| match job.get("trace") {
            None | Some(Value::Null) => "none".to_string(),
            Some(trace) => match trace.get("end") {
                None | Some(Value::Null) => "safety".to_string(),
                Some(Value::Object(end)) => {
                    let mut keys = end.keys().cloned().collect::<Vec<_>>();
                    keys.sort();
                    format!("lasso {}", keys.join(","))
                }
                Some(end) => format!("lasso {end}"),
            },
        })
        .collect()
}

fn without_trace(result: &Value) -> Value {
    let mut result = result.clone();
    for job in result["jobs"].as_array_mut().unwrap() {
        let job = job.as_object_mut().unwrap();
        super::replay_comparison::retain_coverage(job);
        job.remove("trace");
        job.remove("diagnosis");
    }
    result
}

#[test]
fn the_liveness_search_gives_the_verdicts_and_trace_kinds_of_the_scc_queue() {
    let arguments = ["--engine", "native", "--workers", "1"];
    let pairs = parallel(FIXTURES, |model| {
        let (code, report) = run(model, &arguments);
        assert_lasso_replay(&report);
        let new = results(code, &report, true);
        let mut with = arguments.to_vec();
        with.extend(["--disable-opt", "liveness-search"]);
        let (code, report) = run(model, &with);
        assert_lasso_replay(&report);
        (new, results(code, &report, true))
    });
    let wrong = FIXTURES
        .iter()
        .zip(pairs)
        .filter(|(_, (new, queue))| {
            without_trace(new) != without_trace(queue) || trace_kinds(new) != trace_kinds(queue)
        })
        .map(|(model, (new, queue))| format!("{model}:\n  search {new}\n  queue  {queue}"))
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

const LITERAL_FIXTURES: &[&str] = &[
    "examples/public/ports/ReadersWriters/model.tal",
    "tests/fixtures/contracts/temporal_equality.tal",
    "tests/fixtures/process/dining_philosophers_pcal.tal",
    "tests/fixtures/liveness/nested_trigger.tal",
    "tests/fixtures/liveness/lasso_answer.tal",
    "examples/public/ports/nbacg_guer01/model.tal",
    "tests/fixtures/liveness/generated_false_implication.tal",
    "tests/fixtures/meaning/stopped_always.tal",
    "tests/fixtures/correctness/c28.tal",
];

#[test]
fn the_literals_of_full_states_are_read_after_the_search() {
    read_at_publication(
        LITERAL_FIXTURES,
        "liveness_atoms",
        "\"reason\":\"full states: the state literals are read after the search\"",
    );
}

const STEP_FIXTURES: &[&str] = &[
    "tests/fixtures/liveness/view-step-successor.tal",
    "tests/fixtures/temporal_steps/counter.tal",
    "tests/fixtures/view-safety/gaps/fair_on_written.tal",
    "tests/fixtures/view-safety/gaps/instance_write_liveness.tal",
];

#[test]
fn the_step_atoms_read_at_publication_are_the_step_atoms_after_the_search() {
    read_at_publication(STEP_FIXTURES, "liveness_steps", "\"from_search\":true");
}

const READER_FIXTURES: &[&str] = &[
    "tests/fixtures/liveness/lasso_answer.tal",
    "tests/fixtures/contracts/temporal_equality.tal",
    "tests/fixtures/liveness/nested_trigger.tal",
    "tests/fixtures/liveness/fair-constraint-boundary.tal",
    "tests/fixtures/liveness/constraint.tal",
    "tests/fixtures/liveness/view-step-successor.tal",
];

#[test]
fn the_edges_read_from_the_log_are_the_edges_of_the_graph() {
    let mut fixtures: Vec<&str> = READER_FIXTURES.to_vec();
    for model in LITERAL_FIXTURES.iter().chain(STEP_FIXTURES) {
        if !fixtures.contains(model) {
            fixtures.push(model);
        }
    }
    read_at_publication(&fixtures, "liveness_edge_log", "\"from_log\":true");
    let arguments = ["--engine", "native", "--workers", "1"];
    for model in &READER_FIXTURES[..3] {
        let (code, report) = run(model, &arguments);
        let result = results(code, &report, true);
        assert!(
            trace_kinds(&result)
                .iter()
                .any(|kind| kind.starts_with("lasso")),
            "{model}: no counterexample: {result}"
        );
    }
}

fn read_at_publication(fixtures: &[&str], event: &str, used: &str) {
    let folder =
        std::env::temp_dir().join(format!("talia-livedisk-e1-{event}-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let arguments = ["--engine", "native", "--workers", "1"];
    let event = format!("\"{event}\"");
    let used = used.to_string();
    let wrong = parallel(fixtures, |model| {
        let log = folder.join(model.replace('/', "_") + ".log");
        let log_text = log.to_string_lossy().to_string();
        let mut with = arguments.to_vec();
        with.extend(["--engine-log", &log_text]);
        let (code, report) = run_with(model, &with, &[("TALIA_CHECK_LIVENESS_ATOMS", "1")]);
        let checked = results(code, &report, true);
        let (code, report) = run(model, &arguments);
        let plain = results(code, &report, true);
        let took = std::fs::read_to_string(&log)
            .unwrap_or_default()
            .lines()
            .any(|line| line.contains(&event) && line.contains(&used));
        if checked != plain {
            Some(format!(
                "{model}: the checked run differs:\n  {checked}\n  {plain}"
            ))
        } else if !took {
            Some(format!("{model}: no {event} event with {used}"))
        } else {
            None
        }
    });
    let _ = std::fs::remove_dir_all(&folder);
    let wrong: Vec<String> = wrong.into_iter().flatten().collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_liveness_only_group_keeps_no_edge_rows() {
    let folder = std::env::temp_dir().join(format!("talia-livedisk-rows-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let cases = [
        (
            "tests/fixtures/liveness/fair-constraint-boundary.tal",
            false,
        ),
        ("tests/fixtures/liveness/lasso_answer.tal", false),
        ("tests/fixtures/liveness/view-step-successor.tal", true),
    ];
    let wrong = parallel(&cases, |(model, kept)| {
        let log = folder.join(model.replace('/', "_") + ".log");
        let log_text = log.to_string_lossy().to_string();
        let arguments = [
            "--engine",
            "native",
            "--workers",
            "1",
            "--engine-log",
            &log_text,
        ];
        let (code, report) = run(model, &arguments);
        let new = results(code, &report, true);
        let event = std::fs::read_to_string(&log)
            .unwrap_or_default()
            .lines()
            .find(|line| line.contains("\"liveness_rows\""))
            .map(str::to_string)
            .unwrap_or_default();
        let mut with = arguments[..4].to_vec();
        with.extend(["--disable-opt", "liveness-search"]);
        let (code, report) = run(model, &with);
        let kept_rows = results(code, &report, true);
        if !event.contains(&format!("\"kept\":{kept}")) {
            Some(format!(
                "{model}: liveness_rows event {event:?}, expected kept {kept}"
            ))
        } else if without_trace(&new) != without_trace(&kept_rows)
            || trace_kinds(&new) != trace_kinds(&kept_rows)
        {
            Some(format!(
                "{model}:\n  without rows {new}\n  with rows    {kept_rows}"
            ))
        } else {
            None
        }
    });
    let _ = std::fs::remove_dir_all(&folder);
    let wrong: Vec<String> = wrong.into_iter().flatten().collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn the_small_product_gives_the_trace_of_the_whole_product() {
    let folder = std::env::temp_dir().join(format!("talia-livedisk-small-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let arguments = ["--engine", "native", "--workers", "1"];
    let outcomes = parallel(FIXTURES, |model| {
        let log = folder.join(model.replace('/', "_") + ".log");
        let log_text = log.to_string_lossy().to_string();
        let mut with = arguments.to_vec();
        with.extend(["--engine-log", &log_text]);
        let (code, report) = run_with(model, &with, &[("TALIA_CHECK_LIVENESS_ATOMS", "1")]);
        let checked = results(code, &report, true);
        let (code, report) = run(model, &arguments);
        let plain = results(code, &report, true);
        let events: Vec<String> = std::fs::read_to_string(&log)
            .unwrap_or_default()
            .lines()
            .filter(|line| line.contains("\"liveness_small_product\""))
            .map(str::to_string)
            .collect();
        (checked, plain, events)
    });
    let _ = std::fs::remove_dir_all(&folder);
    let mut wrong = Vec::new();
    for (model, (checked, plain, events)) in FIXTURES.iter().zip(&outcomes) {
        if checked != plain {
            wrong.push(format!(
                "{model}: the checked run differs:\n  {checked}\n  {plain}"
            ));
        }
        for event in events {
            if !event.contains("\"compared\":true") {
                wrong.push(format!("{model}: a small product not compared: {event}"));
            }
        }
        if READER_FIXTURES[..2].contains(model) && events.is_empty() {
            wrong.push(format!("{model}: no liveness_small_product event"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    let used = outcomes
        .iter()
        .filter(|(_, _, events)| !events.is_empty())
        .count();
    assert!(used >= 20, "only {used} fixtures used the small product");
}

#[test]
fn the_stacks_on_disk_give_the_results_of_the_stacks_in_ram() {
    let folder = std::env::temp_dir().join(format!("talia-livedisk-stacks-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    let arguments = ["--engine", "native", "--workers", "1"];
    let outcomes = parallel(FIXTURES, |model| {
        let log = folder.join(model.replace('/', "_") + ".log");
        let log_text = log.to_string_lossy().to_string();
        let mut with = arguments.to_vec();
        with.extend(["--engine-log", &log_text]);
        let (code, report) = run_with(model, &with, &[("TALIA_LIVENESS_STACK_BYTES", "64")]);
        assert_lasso_replay(&report);
        let paged = results(code, &report, true);
        let (code, report) = run(model, &arguments);
        let plain = results(code, &report, true);
        let wrote = std::fs::read_to_string(&log)
            .unwrap_or_default()
            .lines()
            .any(|line| {
                line.contains("\"liveness_search\"") && !line.contains("\"pages_written\":0")
            });
        (paged, plain, wrote)
    });
    let _ = std::fs::remove_dir_all(&folder);
    let wrong: Vec<String> = FIXTURES
        .iter()
        .zip(&outcomes)
        .filter(|(_, (paged, plain, _))| paged != plain)
        .map(|(model, (paged, plain, _))| format!("{model}:\n  paged {paged}\n  plain {plain}"))
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    let paged = outcomes.iter().filter(|(_, _, wrote)| *wrote).count();
    assert!(paged >= 10, "only {paged} fixtures paged a stack");
}

#[test]
fn replay_comparison_without_trace_retains_every_coverage_field() {
    let base = serde_json::json!({ "jobs": [{
        "actual": "Counterexample", "states": 3,
        "trace": { "end": { "loop": 0 } }, "diagnosis": { "kind": "loop" },
        "replay": { "steps": 2, "checked": true, "path": true,
            "property": true, "fairness": true, "not_checked": null }
    }] });
    let mut longer = base.clone();
    longer["jobs"][0]["trace"] = serde_json::json!({ "end": { "loop": 1 } });
    longer["jobs"][0]["replay"]["steps"] = serde_json::json!(5);
    assert_eq!(without_trace(&base), without_trace(&longer));
    for key in ["checked", "path", "property", "fairness", "not_checked"] {
        let mut changed = longer.clone();
        changed["jobs"][0]["replay"][key] = serde_json::json!("different coverage");
        assert_ne!(without_trace(&base), without_trace(&changed), "{key}");
    }
    longer["jobs"][0]["states"] = serde_json::json!(7);
    assert_ne!(without_trace(&base), without_trace(&longer));
}
