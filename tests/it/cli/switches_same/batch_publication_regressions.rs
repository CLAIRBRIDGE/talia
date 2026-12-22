use super::{budget_stops_temporal_jobs, checked, event};
use serde_json::Value;

const RESOURCE: &str = "tests/fixtures/batch-publication/temporal-resource.tal";

fn safety_prefix_replays(report: &Value) -> &Value {
    let jobs = report["report"]["jobs"].as_array().unwrap();
    let safety = jobs
        .iter()
        .find(|job| job["property"] == "unchanged_state")
        .unwrap();
    assert_eq!(safety["actual"], "Counterexample", "{safety}");
    assert_eq!(safety["replay"]["checked"], true, "{safety}");
    assert_eq!(safety["trace"]["steps"].as_array().unwrap().len(), 2);
    safety
}

fn resource_prefix(report: &Value, kind: &str) {
    let safety = safety_prefix_replays(report);
    let jobs = report["report"]["jobs"].as_array().unwrap();
    let temporal = jobs
        .iter()
        .find(|job| job["property"] == "unchanged")
        .unwrap();
    for field in ["actual", "matched", "trace", "error", "reason", "replay"] {
        assert_eq!(temporal[field], safety[field], "{kind}: {temporal}");
    }
    let tautology = jobs
        .iter()
        .find(|job| job["property"] == "tautology")
        .unwrap();
    if kind == "max-millis" {
        budget_stops_temporal_jobs(report, "max_millis");
    } else {
        assert_eq!(
            tautology["actual"],
            if kind == "timeout" {
                "Timeout"
            } else {
                "ToolError"
            }
        );
        assert!(!tautology["matched"].as_bool().unwrap());
        assert!(tautology["trace"].is_null());
        if kind == "timeout" {
            assert_eq!(tautology["error"], "native exploration timed out");
        }
    }
    if kind == "disk" {
        assert_eq!(temporal["matched"], true);
        assert!(temporal["error"].is_null());
        assert_eq!(
            tautology["error"],
            format!("Talia {RESOURCE}:4:1: spill disk limit reached at publication boundary")
        );
    } else {
        assert!(
            safety["error"]
                .as_str()
                .unwrap()
                .contains("the search stopped")
        );
    }
}

#[test]
fn batch_publication_resource_prefix_keeps_state_always_like_invariant() {
    for disabled in [false, true] {
        for workers in ["1", "4"] {
            let (report, events) = checked(
                RESOURCE,
                workers,
                "1",
                disabled,
                &[],
                &[
                    ("TALIA_TEST_RESOURCE_STOP_IN_PUBLICATION", "13"),
                    ("TALIA_TEST_RESOURCE_STOP_KIND", "disk"),
                ],
            );
            resource_prefix(&report, "disk");
            assert!(event(&events, "ordered_resource_stop").any(|e| e["point"] == "publication"));
            assert_eq!(event(&events, "liveness_seal").count(), 0);
        }
    }
    for kind in ["timeout", "memory", "disk", "max-millis", "interrupt"] {
        if kind == "interrupt" && !cfg!(unix) {
            continue;
        }
        let extra = if kind == "max-millis" {
            &["--max-millis", "120000"][..]
        } else {
            &[][..]
        };
        let (report, events) = checked(
            RESOURCE,
            "4",
            "1",
            false,
            extra,
            &[
                ("TALIA_TEST_RESOURCE_STOP_AFTER_BATCH", "2"),
                ("TALIA_TEST_RESOURCE_STOP_MIN_STATES", "13"),
                ("TALIA_TEST_RESOURCE_STOP_KIND", kind),
            ],
        );
        resource_prefix(&report, kind);
        assert_eq!(event(&events, "liveness_seal").count(), 0, "{kind}");
    }
}

#[test]
fn batch_publication_state_budget_keeps_state_always_and_invariant() {
    for workers in ["1", "4"] {
        let (batch, events) = checked(RESOURCE, workers, "1", false, &["--max-states", "14"], &[]);
        let (whole, whole_events) =
            checked(RESOURCE, workers, "1", true, &["--max-states", "14"], &[]);
        assert_eq!(batch, whole);
        budget_stops_temporal_jobs(&batch, "max_states");
        safety_prefix_replays(&batch);
        assert_eq!(event(&events, "liveness_seal").count(), 0);
        assert_eq!(event(&whole_events, "liveness_seal").count(), 0);
    }
}

#[test]
fn batch_publication_resource_stops_inside_publication() {
    for kind in ["timeout", "memory", "disk", "max-millis", "interrupt"] {
        if kind == "interrupt" && !cfg!(unix) {
            continue;
        }
        {
            let point = "publication";
            let setting = ("TALIA_TEST_RESOURCE_STOP_IN_PUBLICATION", "14");
            let mut extra = vec![];
            if kind == "max-millis" {
                extra.extend(["--max-millis", "120000"]);
            }
            let (report, events) = checked(
                RESOURCE,
                "4",
                "1",
                false,
                &extra,
                &[setting, ("TALIA_TEST_RESOURCE_STOP_KIND", kind)],
            );
            if kind == "max-millis" {
                safety_prefix_replays(&report);
                budget_stops_temporal_jobs(&report, "max_millis");
            } else {
                resource_prefix(&report, kind);
            }
            let safety = safety_prefix_replays(&report);
            let temporal = report["report"]["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .find(|job| job["property"] == "unchanged")
                .unwrap();
            assert_eq!(temporal["actual"], "Counterexample");
            assert_eq!(temporal["trace"], safety["trace"]);
            assert_eq!(temporal["replay"]["checked"], true);
            assert!(
                event(&events, "ordered_resource_stop").any(|e| e["point"] == point),
                "{kind} {point}"
            );
            assert_eq!(event(&events, "liveness_seal").count(), 0, "{kind} {point}");
            assert_eq!(
                event(&events, "ordered_level_rollback").count(),
                0,
                "{kind} {point}"
            );
        }
    }
}

#[test]
fn batch_publication_state_bound_keeps_the_facts_before_it() {
    let model = "tests/fixtures/batch-publication/tail-facts.tal";
    for workers in ["1", "4", "8"] {
        let (batch, events) = checked(model, workers, "1", false, &["--max-states", "8"], &[]);
        let (whole, _) = checked(model, workers, "1", true, &["--max-states", "8"], &[]);
        assert_eq!(batch, whole, "{workers}");
        budget_stops_temporal_jobs(&batch, "max_states");
        let jobs = batch["report"]["jobs"].as_array().unwrap();
        assert!(
            jobs.iter()
                .any(|job| { job["property"] == "last_lane" && job["actual"] == "Counterexample" })
        );
        assert!(
            jobs.iter()
                .any(|job| { job["property"] == "nonnegative" && job["actual"] == "NotChecked" })
        );
        assert_eq!(event(&events, "liveness_seal").count(), 0);
    }
}

#[test]
fn batch_publication_keeps_the_temporal_publication_before_an_error() {
    let model = "tests/fixtures/batch-publication/temporal-rollback.tal";
    for workers in ["1", "4", "8"] {
        let (batch, events) = checked(model, workers, "1", false, &[], &[]);
        let (whole, _) = checked(model, workers, "1", true, &[], &[]);
        assert_eq!(batch, whole);
        assert!(event(&events, "ordered_batch_published").next().is_some());
        assert_eq!(event(&events, "ordered_level_rollback").count(), 0);
        let job = batch["report"]["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == "unchanged")
            .unwrap();
        assert_eq!(job["actual"], "Counterexample", "{job}");
        assert!(!job["trace"].is_null());
    }
}

#[test]
fn batch_publication_spill_before_an_error_matches() {
    let model = "tests/fixtures/batch-publication/expansion-runtime-error.tal";
    for workers in ["1", "4"] {
        for extra in [&[][..], &["--exact"][..]] {
            for at in ["8", "14"] {
                let settings = [("TALIA_TEST_SPILL_AT_STATES", at)];
                let (batch, events) = checked(model, workers, "1", false, extra, &settings);
                let (whole, whole_events) = checked(model, workers, "1", true, extra, &settings);
                assert_eq!(batch, whole, "{workers} {extra:?} {at}");
                assert!(
                    event(&events, "ordered_expansion").any(|e| e["start"].as_u64().unwrap() > 0)
                );
                assert_eq!(event(&events, "ordered_level_rollback").count(), 0);
                for log in [&events, &whole_events] {
                    let spilled =
                        event(log, "spill").any(|e| e["complete"] == true && e["states"] == 8);
                    assert_eq!(spilled, at == "8", "{workers} {extra:?} {at}");
                }
                assert_eq!(event(&events, "liveness_seal").count(), 0);
            }
        }
    }
}

#[test]
fn batch_publication_capture_uses_whole_levels() {
    let model = "tests/fixtures/batch-publication/edges.tal";
    let folder = std::env::temp_dir().join(format!("talia-batch-capture-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    let path = folder.to_string_lossy().into_owned();
    for extra in [&["--graph"][..], &["--graph-dir", path.as_str()][..]] {
        let (_, events) = checked(model, "4", "1", false, extra, &[]);
        let expansions: Vec<_> = event(&events, "ordered_expansion").collect();
        assert!(!expansions.is_empty());
        assert!(
            expansions
                .iter()
                .all(|e| e["batch_publication"] == false && e["start"] == 0)
        );
        assert_eq!(event(&events, "ordered_batch_published").count(), 0);
    }
    let _ = std::fs::remove_dir_all(folder);
}

#[test]
fn batch_publication_symmetry_and_view_cross_batches() {
    for model in [
        "tests/fixtures/symmetry/temporal-fairness.tal",
        "tests/fixtures/batch-publication/view.tal",
    ] {
        for workers in ["1", "4"] {
            let (batch, events) = checked(model, workers, "1", false, &[], &[]);
            let (whole, _) = checked(model, workers, "1", true, &[], &[]);
            assert_eq!(batch, whole, "{model} {workers}");
            assert!(
                event(&events, "ordered_expansion").any(|e| {
                    e["batch_publication"] == true && e["start"].as_u64().unwrap() > 0
                }),
                "{model}"
            );
        }
    }
}

#[test]
fn batch_publication_small_batch_subset_keeps_other_switch_results() {
    let rows = [
        ("liveness", "tests/fixtures/liveness/ring.tal"),
        ("temporal", "tests/fixtures/temporal_steps/counter.tal"),
        (
            "refinement",
            "tests/fixtures/liveness/refine-view/refine_view.tal",
        ),
        ("symmetry", "tests/fixtures/symmetry/temporal-fairness.tal"),
        ("view", "tests/fixtures/batch-publication/view.tal"),
    ];
    for (name, model) in rows {
        for workers in ["1", "4"] {
            let (default, _) = checked(model, workers, "2", false, &[], &[]);
            let (whole, _) = checked(model, workers, "2", true, &[], &[]);
            let (serial, _) = checked(
                model,
                workers,
                "2",
                false,
                &["--disable-opt", "parallel-publish"],
                &[],
            );
            assert_eq!(default, whole, "{name} {workers}");
            assert_eq!(default, serial, "{name} {workers}");
        }
    }
}

#[test]
fn batch_publication_source_stop_ends_the_search() {
    let model = "tests/fixtures/batch-publication/expansion-runtime-error.tal";
    for disabled in [false, true] {
        let (_, events) = checked(model, "4", "1", disabled, &["--stop-at-first"], &[]);
        assert_eq!(event(&events, "ordered_expansion").count(), 1);
        assert!(event(&events, "ordered_expansion").all(|e| e["batch_publication"] == false));
        assert_eq!(event(&events, "liveness_seal").count(), 0);
        assert_eq!(event(&events, "memory").count(), 2);
    }
    let (_, events) = checked(
        "tests/fixtures/batch-publication/edges.tal",
        "1",
        "1",
        true,
        &[],
        &[],
    );
    assert!(event(&events, "ordered_expansion").count() > 1);
    assert_eq!(event(&events, "memory").count(), 2);
}
