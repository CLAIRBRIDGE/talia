use super::{budget_stops_temporal_jobs, checked, edge_facts, event};
use serde_json::Value;

const HEAP: &str = "tests/fixtures/batch-publication/heap-sources.tal";
const HANDLE: u64 = 24;
const FACTS: [(&str, &str); 2] = [
    ("TALIA_TEST_LIVENESS_EDGE_FACTS", "1"),
    ("TALIA_CHECK_LIVENESS_ATOMS", "1"),
];

fn releases(events: &[Value]) -> Vec<(u64, u64)> {
    event(events, "ordered_batch_published")
        .map(|e| {
            (
                e["released"].as_u64().unwrap(),
                e["released_bytes"].as_u64().unwrap(),
            )
        })
        .collect()
}

fn first(events: &[Value], name: &str) -> usize {
    events
        .iter()
        .position(|e| e["event"] == name)
        .unwrap_or_else(|| panic!("no {name} event"))
}

fn split_counts_retained_bytes(events: &[Value]) -> u64 {
    let mut released = 0;
    for sample in event(events, "memory") {
        let split = &sample["ordered_frontier"];
        if split.is_null() {
            continue;
        }
        let number = |field: &str| split[field].as_u64().unwrap();
        let count = number("expanded_count");
        assert_eq!(number("released_count"), count, "{sample}");
        assert_eq!(
            number("expanded_encoding_bytes"),
            count * HANDLE,
            "{sample}"
        );
        assert_eq!(
            sample["frontier"].as_u64().unwrap(),
            number("current_encoding_bytes")
                + number("next_encoding_bytes")
                + number("candidate_accounted_bytes")
                + number("publication_pending_bytes"),
            "{sample}"
        );
        released = released.max(split["released_bytes"].as_u64().unwrap());
    }
    released
}

#[test]
fn batch_publication_release_frees_heap_sources_after_a_spill() {
    let mut settings = FACTS.to_vec();
    settings.push(("TALIA_TEST_SPILL_AT_STATES", "8"));
    for workers in ["1", "4", "8"] {
        let (batch, events) = checked(HEAP, workers, "2", false, &[], &settings);
        let (whole, whole_events) = checked(HEAP, workers, "2", true, &[], &settings);
        assert_eq!(batch, whole, "{workers}");
        assert_eq!(edge_facts(&events), edge_facts(&whole_events), "{workers}");
        assert!(event(&events, "spill").any(|e| e["complete"] == true));
        let released = releases(&events);
        assert_eq!(released.len(), 12, "{released:?}");
        assert!(
            released
                .iter()
                .all(|(count, bytes)| *count == 2 && *bytes > 0)
        );
        assert_eq!(event(&whole_events, "ordered_batch_published").count(), 0);
        assert!(split_counts_retained_bytes(&events) > 0);
        let jobs = batch["report"]["jobs"].as_array().unwrap();
        assert!(jobs.iter().all(|job| job["states"] == 24), "{jobs:?}");
        let finishes = jobs
            .iter()
            .find(|job| job["property"] == "finishes")
            .unwrap();
        assert_eq!(finishes["actual"], "Holds", "{finishes}");
    }
}

#[test]
fn batch_publication_release_moves_the_estimate_only_after_a_spill() {
    for workers in ["1", "4", "8"] {
        for spill in [None, Some("8")] {
            let settings: Vec<_> = spill
                .map(|at| ("TALIA_TEST_SPILL_AT_STATES", at))
                .into_iter()
                .collect();
            let heap_rows = ["--disable-opt", "row-slabs"];
            let (_, events) = checked(HEAP, workers, "2", false, &heap_rows, &settings);
            let case = format!("{workers} {spill:?}");
            assert_eq!(
                event(&events, "spill").count(),
                usize::from(spill.is_some()),
                "{case}"
            );
            let published: Vec<_> = event(&events, "ordered_batch_published").collect();
            assert_eq!(published.len(), 12, "{case}");
            for e in published {
                let before = e["estimate_before_release"].as_u64().unwrap();
                let after = e["estimate_after_release"].as_u64().unwrap();
                let released = e["released_bytes"].as_u64().unwrap();
                assert!(released > 0, "{case}: {e}");
                let expected = if spill.is_some() {
                    before - released
                } else {
                    before
                };
                assert_eq!(after, expected, "{case}: {e}");
            }
        }
    }
}

#[test]
fn batch_publication_release_keeps_every_stop_inside_a_level() {
    let routes: &[(&str, &[(&str, &str)], &[&str])] = &[
        (
            "timeout",
            &[("TALIA_TEST_RESOURCE_STOP_KIND", "timeout")],
            &[],
        ),
        (
            "memory",
            &[("TALIA_TEST_RESOURCE_STOP_KIND", "memory")],
            &[],
        ),
        ("disk", &[("TALIA_TEST_RESOURCE_STOP_KIND", "disk")], &[]),
        (
            "transient",
            &[("TALIA_TEST_RESOURCE_STOP_KIND", "transient")],
            &[],
        ),
        (
            "max-millis",
            &[("TALIA_TEST_RESOURCE_STOP_KIND", "max-millis")],
            &["--max-millis", "120000"],
        ),
        (
            "interrupt",
            &[("TALIA_TEST_RESOURCE_STOP_KIND", "interrupt")],
            &[],
        ),
        (
            "cancel",
            &[("TALIA_TEST_STOP_AFTER_PUBLICATION_BATCH", "3")],
            &[],
        ),
        ("max-states", &[], &["--max-states", "11"]),
    ];
    for workers in ["1", "4", "8"] {
        for (name, route, extra) in routes {
            if *name == "interrupt" && !cfg!(unix) {
                continue;
            }
            let mut settings = route.to_vec();
            settings.push(("TALIA_TEST_SPILL_AT_STATES", "8"));
            if settings[0].0 == "TALIA_TEST_RESOURCE_STOP_KIND" {
                settings.push(("TALIA_TEST_RESOURCE_STOP_AFTER_BATCH", "3"));
            }
            let (report, events) = checked(HEAP, workers, "1", false, extra, &settings);
            let case = format!("{workers} {name}");
            let released = releases(&events);
            let expected = if *name == "max-states" { 4 } else { 3 };
            assert_eq!(released.len(), expected, "{case}: {released:?}");
            assert!(
                released
                    .iter()
                    .all(|(count, bytes)| *count == 1 && *bytes > 0)
            );
            assert!(split_counts_retained_bytes(&events) > 0, "{case}");
            let expansions: Vec<_> = event(&events, "ordered_expansion").collect();
            if *name == "max-states" {
                assert_eq!(expansions.last().unwrap()["start"], 3, "{case}");
            } else {
                assert_eq!(expansions.len(), 3, "{case}");
            }
            if !route.is_empty() && route[0].0 == "TALIA_TEST_RESOURCE_STOP_KIND" {
                let published = events
                    .iter()
                    .rposition(|e| e["event"] == "ordered_batch_published")
                    .unwrap();
                assert!(
                    published < first(&events, "ordered_resource_stop"),
                    "{case}"
                );
            }
            assert_eq!(
                event(&events, "ordered_level_rollback").count(),
                0,
                "{case}"
            );
            let jobs = report["report"]["jobs"].as_array().unwrap();
            let early = jobs.iter().find(|job| job["property"] == "early").unwrap();
            assert_eq!(early["actual"], "Counterexample", "{case}: {early}");
            assert!(!early["trace"].is_null(), "{case}: {early}");
            match *name {
                "max-millis" => budget_stops_temporal_jobs(&report, "max_millis"),
                "max-states" => budget_stops_temporal_jobs(&report, "max_states"),
                _ => {
                    let temporal = jobs.iter().filter(|job| super::is_temporal(job));
                    for job in temporal {
                        let expected = match *name {
                            "timeout" => "Timeout",
                            "cancel" => job["actual"].as_str().unwrap(),
                            _ => "ToolError",
                        };
                        assert_ne!(job["actual"], "Holds", "{case}: {job}");
                        assert_eq!(job["actual"], expected, "{case}: {job}");
                    }
                }
            }
            if *name == "interrupt" {
                assert_eq!(report["exit"], 130, "{case}");
            }
        }
    }
}

#[test]
fn batch_publication_release_keeps_the_work_before_a_stop_and_late_sources() {
    let fixture = |name: &str| format!("tests/fixtures/batch-publication/{name}.tal");
    let cases: &[(&str, &str, &[&str], bool)] = &[
        ("tail-facts", "1", &["--max-states", "8"], false),
        ("expansion-runtime-error", "1", &[], true),
        (
            "expansion-runtime-error",
            "1",
            &["--max-states", "14"],
            true,
        ),
        ("temporal-rollback", "1", &[], true),
        ("publication-runtime-error", "1", &[], false),
        ("assertion-only", "1", &[], false),
        ("resource", "4", &[], false),
        ("heap-sources", "3", &["--disable-opt", "row-slabs"], false),
    ];
    for workers in ["1", "4", "8"] {
        for (name, sources, extra, stopped) in cases {
            let model = fixture(name);
            let (batch, events) = checked(&model, workers, sources, false, extra, &FACTS);
            let (whole, whole_events) = checked(&model, workers, sources, true, extra, &FACTS);
            let case = format!("{name} {workers} {extra:?}");
            assert_eq!(batch, whole, "{case}");
            if !stopped {
                assert_eq!(edge_facts(&events), edge_facts(&whole_events), "{case}");
            }
            let released = releases(&events);
            assert!(!released.is_empty(), "{case}");
            split_counts_retained_bytes(&events);
            let published = first(&events, "ordered_batch_published");
            assert!(published < events.len(), "{case}");
            assert_eq!(
                event(&events, "ordered_level_rollback").count(),
                0,
                "{case}"
            );
            let jobs = batch["report"]["jobs"].as_array().unwrap();
            match *name {
                "assertion-only" => {
                    assert!(jobs.iter().all(|job| job["states"] == 16), "{jobs:?}");
                    let below = jobs.iter().find(|job| job["property"] == "below").unwrap();
                    assert_eq!(below["actual"], "Counterexample", "{below}");
                    assert!(released.len() >= 12, "{case}: {released:?}");
                }
                "resource" => {
                    let counts: Vec<_> = released.iter().map(|(count, _)| *count).collect();
                    assert_eq!(counts, [4, 2, 4, 2], "{case}");
                }
                "heap-sources" => {
                    let counts: Vec<_> = released.iter().map(|(count, _)| *count).collect();
                    assert_eq!(counts, [3, 3, 2, 3, 3, 2, 3, 3, 2], "{case}");
                    assert!(released.iter().all(|(_, bytes)| *bytes > 0), "{case}");
                }
                _ => {}
            }
        }
    }
}
