use super::{budget_stops_temporal_jobs, checked, edge_facts, event};

#[test]
fn batch_publication_shared_target_preserves_edges_and_parents() {
    let model = "tests/fixtures/batch-publication/shared.tal";
    let settings = [
        ("TALIA_TEST_LIVENESS_EDGE_FACTS", "1"),
        ("TALIA_CHECK_LIVENESS_ATOMS", "1"),
    ];
    for workers in ["1", "4", "8"] {
        let (batch, events) = checked(model, workers, "1", false, &[], &settings);
        let (whole, whole_events) = checked(model, workers, "1", true, &[], &settings);
        assert_eq!(batch, whole, "{workers}");
        let facts = edge_facts(&events);
        assert_eq!(facts, edge_facts(&whole_events));
        assert!(
            batch["report"]["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .all(|job| job["transitions"] == 6 && job["states"] == 5 && job["error"].is_null())
        );
        assert!(facts.iter().any(|edge| {
            facts.iter().any(|later| {
                edge["target"] == later["target"]
                    && edge["source"] != later["source"]
                    && !edge["source"].is_null()
                    && !later["source"].is_null()
            })
        }));
        assert_eq!(
            event(&events, "ordered_expansion")
                .filter(|e| e["start"] != 0)
                .count(),
            3
        );
        assert!(event(&events, "liveness_seal").any(|e| e["ready"] == true));
    }
}

#[test]
fn batch_publication_deterministic_ends_match_without_retry() {
    for workers in ["1", "4", "8"] {
        for (model, extra, error_first, batched) in [
            (
                "tests/fixtures/batch-publication/expansion-runtime-error.tal",
                &[][..],
                true,
                true,
            ),
            (
                "tests/fixtures/batch-publication/publication-runtime-error.tal",
                &[][..],
                false,
                true,
            ),
            (
                "tests/fixtures/batch-publication/expansion-runtime-error.tal",
                &["--max-states", "14"][..],
                true,
                true,
            ),
            (
                "tests/fixtures/batch-publication/edges.tal",
                &["--max-states", "40"][..],
                false,
                true,
            ),
            (
                "tests/fixtures/batch-publication/step-runtime-error.tal",
                &[][..],
                false,
                false,
            ),
            (
                "tests/fixtures/batch-publication/expansion-runtime-error.tal",
                &["--stop-at-first"][..],
                false,
                false,
            ),
        ] {
            let (batch, events) = checked(model, workers, "1", false, extra, &[]);
            let (whole, whole_events) = checked(model, workers, "1", true, extra, &[]);
            assert_eq!(batch, whole, "{model} {workers} {extra:?}");
            if extra.contains(&"--max-states") {
                if error_first {
                    let jobs = batch["report"]["jobs"].as_array().unwrap();
                    assert!(jobs.iter().all(|job| job["incomplete"].is_null()));
                    let temporal = jobs.iter().find(|job| super::is_temporal(job)).unwrap();
                    assert_eq!(temporal["actual"], "ToolError", "{temporal}");
                    assert!(temporal["trace"].is_null());
                    assert!(jobs.iter().any(|job| {
                        job["property"] == "first_source" && job["actual"] == "Counterexample"
                    }));
                } else {
                    budget_stops_temporal_jobs(&batch, "max_states");
                }
            }
            let final_memory = event(&events, "memory").last().unwrap();
            let whole_memory = event(&whole_events, "memory").last().unwrap();
            for field in ["states", "state_bytes", "edge_heap", "shared"] {
                assert_eq!(final_memory[field], whole_memory[field], "{model}: {field}");
            }
            assert_eq!(event(&events, "ordered_reference_retry").count(), 0);
            assert!(event(&events, "ordered_expansion").all(|e| e["batch_publication"] == batched));
            if batched {
                assert!(
                    event(&events, "ordered_expansion").any(|e| e["start"].as_u64().unwrap() >= 2)
                );
            }
            assert_eq!(event(&events, "liveness_seal").count(), 0);
        }
    }
}

#[test]
fn batch_publication_resource_stops_use_base_results_and_seal() {
    for kind in ["timeout", "memory", "disk", "max-millis", "interrupt"] {
        if kind == "interrupt" && !cfg!(unix) {
            continue;
        }
        let settings = [
            ("TALIA_TEST_RESOURCE_STOP_AFTER_BATCH", "2"),
            ("TALIA_TEST_RESOURCE_STOP_KIND", kind),
        ];
        let extra = if kind == "max-millis" {
            &["--max-millis", "120000"][..]
        } else {
            &[][..]
        };
        let (stopped, events) = checked(
            "tests/fixtures/batch-publication/resource.tal",
            "4",
            "1",
            false,
            extra,
            &settings,
        );
        assert_eq!(event(&events, "ordered_expansion").count(), 2, "{kind}");
        assert_eq!(
            event(&events, "ordered_batch_published").count(),
            2,
            "{kind}"
        );
        assert_eq!(event(&events, "liveness_seal").count(), 0, "{kind}");
        assert_eq!(
            event(&events, "ordered_level_rollback").count(),
            0,
            "{kind}"
        );
        let jobs = stopped["report"]["jobs"].as_array().unwrap();
        let finishes = jobs
            .iter()
            .find(|job| job["property"] == "finishes")
            .unwrap();
        let tautology = jobs
            .iter()
            .find(|job| job["property"] == "tautology")
            .unwrap();
        if kind == "max-millis" {
            budget_stops_temporal_jobs(&stopped, "max_millis");
        } else {
            assert_eq!(
                finishes["actual"],
                if kind == "timeout" {
                    "Timeout"
                } else {
                    "ToolError"
                }
            );
            assert_eq!(
                tautology["actual"],
                if kind == "timeout" {
                    "Timeout"
                } else {
                    "ToolError"
                }
            );
        }
        let early = jobs.iter().find(|job| job["property"] == "early").unwrap();
        assert_eq!(early["actual"], "Counterexample", "{kind}: {early}");
        assert!(!early["trace"].is_null(), "{kind}: {early}");
        if kind == "disk" {
            assert!(early["error"].is_null(), "{early}");
            assert_eq!(early["matched"], true, "{early}");
        } else {
            assert!(!early["error"].is_null(), "{kind}: {early}");
        }
        if kind == "interrupt" {
            assert_eq!(stopped["exit"], 130);
        }
    }
}

#[test]
fn batch_publication_transient_memory_stop_is_avoided() {
    let model = "tests/fixtures/batch-publication/memory.tal";
    let settings = [("TALIA_TEST_MEMORY_WATCH_LIMIT_MB", "2048")];
    let (enough, _) = checked(model, "1", "1", true, &[], &settings);
    let (batch, events) = checked(model, "1", "1", false, &["--memory-limit", "16"], &settings);
    let (whole, whole_events) =
        checked(model, "1", "1", true, &["--memory-limit", "16"], &settings);
    assert_eq!(batch, enough);
    assert!(event(&events, "liveness_seal").any(|event| event["ready"] == true));
    assert_eq!(event(&whole_events, "liveness_seal").count(), 0);
    let jobs = whole["report"]["jobs"].as_array().unwrap();
    assert_eq!(
        jobs.iter()
            .find(|job| job["property"] == "finishes")
            .unwrap()["actual"],
        "ToolError"
    );
    assert_eq!(
        jobs.iter()
            .find(|job| job["property"] == "tautology")
            .unwrap()["actual"],
        "ToolError"
    );
    assert!(jobs.iter().any(|job| {
        job["error"]
            .as_str()
            .is_some_and(|error| error.contains("memory limit reached"))
    }));
    assert_eq!(event(&whole_events, "ordered_reference_retry").count(), 0);
}
