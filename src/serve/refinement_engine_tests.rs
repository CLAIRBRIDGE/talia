use super::tests::{VIEW, source};
use super::*;
use serde_json::{Value, json};

fn engine_view(path: &str, instance: &str, workers: usize, deterministic: bool) -> Value {
    let cache = source(path);
    let snapshot = cache.snapshot();
    let (checked, compilation) = snapshot.compiled().unwrap();
    let jobs = plan::jobs(checked).unwrap();
    let options = explore::Options {
        graph: true,
        workers,
        deterministic,
        ..Default::default()
    };
    let report = explore::check_with_options(&compilation.source, checked, &jobs, &options, true);
    let job = jobs
        .iter()
        .find(|job| {
            job.kind == "refinement" && job.refinement.as_ref().unwrap().instance == instance
        })
        .unwrap();
    let reported = report
        .jobs
        .iter()
        .find(|reported| reported.property == checked.names.display(&job.property))
        .unwrap();
    let trace = (reported.actual == trace::Actual::Counterexample)
        .then_some(reported.trace.as_ref())
        .flatten();
    let view = explore::refinement_view(
        &compilation.source,
        checked,
        job,
        report.graph.as_ref().unwrap(),
        trace,
    )
    .unwrap();
    serde_json::to_value(&view).unwrap()
}

fn without_ids(view: &Value) -> Value {
    let keys = |entries: &Value, fields: &[&str]| {
        let mut rows = entries
            .as_array()
            .unwrap()
            .iter()
            .map(|entry| {
                fields
                    .iter()
                    .map(|field| {
                        let value = &entry[*field];
                        match (*field, value.as_u64()) {
                            ("from" | "to" | "group", Some(index)) => {
                                view["groups"][index as usize]["key"].clone()
                            }
                            _ => value.clone(),
                        }
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        rows.sort_by_key(|row| row.iter().map(Value::to_string).collect::<Vec<_>>());
        rows
    };
    json!({
        "groups": keys(&view["groups"], &["key", "count", "initial", "initial_failed"]),
        "internal": keys(&view["internal"], &["group", "count", "actions"]),
        "crossing": keys(&view["crossing"], &["from", "to", "reference_step", "count", "actions"]),
        "states": view["state_count"],
    })
}

#[test]
fn the_view_is_the_same_at_one_and_eight_workers() {
    for (path, instance) in [
        (format!("{VIEW}/lease_lock_bug.tal"), "spec_lock"),
        (format!("{VIEW}/two_clauses.tal"), "naive_lock"),
        (format!("{VIEW}/near_limit.tal"), "parity"),
    ] {
        let one = engine_view(&path, instance, 1, true);
        let eight = engine_view(&path, instance, 8, true);
        assert_eq!(one, eight, "{path}");
        let free = engine_view(&path, instance, 8, false);
        assert_eq!(without_ids(&one), without_ids(&free), "{path}");
    }
}

#[test]
fn the_fold_at_the_graph_limit_is_timed() {
    let cache = source(&format!("{VIEW}/near_limit.tal"));
    let snapshot = cache.snapshot();
    let (checked, compilation) = snapshot.compiled().unwrap();
    let jobs = plan::jobs(checked).unwrap();
    let options = explore::Options {
        graph: true,
        deterministic: true,
        ..Default::default()
    };
    let report = explore::check_with_options(&compilation.source, checked, &jobs, &options, true);
    let graph = report.graph.as_ref().expect("the graph is under the limit");
    let job = jobs.iter().find(|job| job.kind == "refinement").unwrap();
    let start = std::time::Instant::now();
    let view = explore::refinement_view(&compilation.source, checked, job, graph, None).unwrap();
    let elapsed = start.elapsed();
    let crossing = view.crossing.iter().map(|entry| entry.count).sum::<usize>();
    eprintln!(
        "refinement fold: graph {} bytes, {} states, {} edges, {crossing} step checks, {} init \
         checks, answer {} bytes in {} form, {:.1} ms",
        crate::budget::json_len(graph),
        graph.states.len(),
        graph.edges.len(),
        graph.initial.len(),
        view.full_bytes,
        view.form,
        elapsed.as_secs_f64() * 1000.0,
    );
    assert_eq!(view.form, "counts");
    assert_eq!(view.groups.len(), 2);
    assert!(
        view.crossing
            .iter()
            .all(|entry| entry.reference_step == Some(true))
    );
}

#[test]
fn a_check_that_raises_an_error_is_neither_true_nor_false() {
    let cache = source(&format!("{VIEW}/div_err.tal"));
    let snapshot = cache.snapshot();
    let (checked, compilation) = snapshot.compiled().unwrap();
    let jobs = plan::jobs(checked).unwrap();
    let structural = jobs
        .iter()
        .filter(|job| job.kind != "refinement")
        .cloned()
        .collect::<Vec<_>>();
    let options = explore::Options {
        graph: true,
        deterministic: true,
        ..Default::default()
    };
    let report =
        explore::check_with_options(&compilation.source, checked, &structural, &options, true);
    let job = jobs.iter().find(|job| job.kind == "refinement").unwrap();
    let view = explore::refinement_view(
        &compilation.source,
        checked,
        job,
        report.graph.as_ref().unwrap(),
        None,
    )
    .unwrap();
    let view = serde_json::to_value(&view).unwrap();
    let steps = view["crossing"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| {
            let key = |index: &Value| {
                view["groups"][index.as_u64().unwrap() as usize]["key"]["n"].clone()
            };
            (
                key(&entry["from"]),
                key(&entry["to"]),
                entry["reference_step"].clone(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        steps,
        [
            (json!(0), json!(1), json!(true)),
            (json!(1), json!(2), json!(false)),
            (json!(2), json!(3), Value::Null),
        ]
    );
    let errors = view["errors"].as_array().unwrap();
    assert_eq!(errors.len(), 1, "{view}");
    assert_eq!(errors[0]["check"], "step");
    assert!(
        errors[0]["error"].as_str().unwrap().contains("division"),
        "{view}"
    );
}

#[test]
fn the_view_from_fingerprint_mode_is_the_view_from_full_states() {
    for path in [
        format!("{VIEW}/lease_lock.tal"),
        format!("{VIEW}/lease_lock_bug.tal"),
    ] {
        let view = |fingerprint: bool| {
            let cache = source(&path);
            let snapshot = cache.snapshot();
            let (checked, compilation) = snapshot.compiled().unwrap();
            let jobs = plan::jobs(checked).unwrap();
            let options = explore::Options {
                graph: true,
                deterministic: true,
                fingerprint,
                ..Default::default()
            };
            let report =
                explore::check_with_options(&compilation.source, checked, &jobs, &options, true);
            let job = jobs.iter().find(|job| job.kind == "refinement").unwrap();
            let view = explore::refinement_view(
                &compilation.source,
                checked,
                job,
                report.graph.as_ref().unwrap(),
                None,
            )
            .unwrap();
            serde_json::to_value(&view).unwrap()
        };
        assert_eq!(view(true), view(false), "{path}");
    }
}

#[test]
fn the_recorded_error_form_is_the_engine_answer() {
    let cache = source(&format!("{VIEW}/div_err.tal"));
    let snapshot = cache.snapshot();
    let (checked, compilation) = snapshot.compiled().unwrap();
    let jobs = plan::jobs(checked).unwrap();
    let structural = jobs
        .iter()
        .filter(|job| job.kind != "refinement")
        .cloned()
        .collect::<Vec<_>>();
    let options = explore::Options {
        graph: true,
        deterministic: true,
        ..Default::default()
    };
    let report =
        explore::check_with_options(&compilation.source, checked, &structural, &options, true);
    let job = jobs.iter().find(|job| job.kind == "refinement").unwrap();
    let instance = checked
        .names
        .display(&job.refinement.as_ref().unwrap().instance);
    let answer: Value = serde_json::from_str(&view_answer(
        checked,
        &compilation.source,
        job,
        report.graph.as_ref().unwrap(),
        None,
        instance,
    ))
    .unwrap();
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/serve-ui/fixtures/refinement.recorded.json"
    );
    let recorded: Value = serde_json::from_str(&std::fs::read_to_string(path).unwrap()).unwrap();
    assert_eq!(
        recorded["error_form"]["answer"], answer,
        "serve-ui/fixtures/refinement.recorded.json error_form/answer is not the engine's answer; the engine gives:\n{answer:#}"
    );
}
