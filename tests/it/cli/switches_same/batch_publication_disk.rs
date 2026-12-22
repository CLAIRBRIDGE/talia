use super::{budget_stops_temporal_jobs, checked, event};
use serde_json::{Value, json};

const HEAP: &str = "tests/fixtures/batch-publication/heap-sources.tal";
const OFF: [&str; 2] = ["--disable-opt", "ordered-frontier-disk"];
const FACTS: [(&str, &str); 2] = [
    ("TALIA_TEST_LIVENESS_EDGE_FACTS", "1"),
    ("TALIA_CHECK_LIVENESS_ATOMS", "1"),
];

fn facts(events: &[Value]) -> Vec<Value> {
    events
        .iter()
        .filter_map(|e| {
            let fields: &[&str] = match e["event"].as_str()? {
                "liveness_published_edge" => {
                    &["edge", "source", "target", "label", "flags", "steps"]
                }
                "ordered_expansion" => &["start", "end", "batch_publication"],
                "ordered_level_rollback" => &["states", "transitions", "discarded_step_witnesses"],
                "liveness_seal" => &["ready", "states"],
                "ordered_resource_stop" => &["point", "kind", "states"],
                "ordered_tail" => &["start", "end"],
                _ => return None,
            };
            let mut fact = json!({ "event": e["event"] });
            for field in fields {
                fact[*field] = e[*field].clone();
            }
            Some(fact)
        })
        .collect()
}

fn reads(events: &[Value]) -> usize {
    event(events, "ordered_frontier_disk").count()
}

fn same(
    model: &str,
    workers: &str,
    sources: &str,
    extra: &[&str],
    settings: &[(&str, &str)],
) -> (Value, Vec<Value>) {
    let mut settings = settings.to_vec();
    settings.extend(FACTS);
    let (on, on_events) = checked(model, workers, sources, false, extra, &settings);
    let mut off_extra = extra.to_vec();
    off_extra.extend(OFF);
    let (off, off_events) = checked(model, workers, sources, false, &off_extra, &settings);
    let case = format!("{model} {workers} {sources} {extra:?} {settings:?}");
    assert_eq!(on, off, "{case}");
    assert_eq!(facts(&on_events), facts(&off_events), "{case}");
    assert_eq!(
        reads(&off_events),
        0,
        "{case}: the switch off read the state file"
    );
    assert_eq!(
        event(&off_events, "ordered_frontier_disk_drop").count(),
        0,
        "{case}"
    );
    (on, on_events)
}

#[test]
fn ordered_frontier_disk_matches_resident_frontier_on_every_fixture() {
    let mut models: Vec<_> = std::fs::read_dir("tests/fixtures/batch-publication")
        .unwrap()
        .map(|entry| entry.unwrap().path().to_string_lossy().into_owned())
        .filter(|path| path.ends_with(".tal") && !path.contains("tail-arena"))
        .collect();
    models.sort();
    let mut disk_runs = 0;
    for model in &models {
        let (plain, _) = checked(model, "1", "1", false, &[], &[]);
        let states = plain["report"]["jobs"][0]["states"].as_u64().unwrap_or(2);
        let middle = (states / 2).max(2).to_string();
        for workers in ["1", "4", "8"] {
            for spill in ["1", middle.as_str()] {
                let settings = [("TALIA_TEST_SPILL_AT_STATES", spill)];
                let (_, events) = same(model, workers, "1", &[], &settings);
                disk_runs += usize::from(reads(&events) > 0);
            }
        }
    }
    assert!(
        disk_runs > models.len(),
        "the disk path ran in {disk_runs} runs"
    );
}

#[test]
fn ordered_frontier_disk_reads_after_a_spill_inside_a_batch() {
    for workers in ["1", "4", "8"] {
        let (report, events) = same(
            HEAP,
            workers,
            "1",
            &["--disable-opt", "row-slabs"],
            &[("TALIA_TEST_SPILL_AT_STATES", "12")],
        );
        let drops: Vec<_> = event(&events, "ordered_frontier_disk_drop").collect();
        assert_eq!(drops[0]["from"], 5, "{drops:?}");
        assert_eq!(drops[0]["next"], 5, "{drops:?}");
        assert!(drops[0]["next_bytes"].as_u64().unwrap() > 0, "{drops:?}");
        let read: Vec<_> = event(&events, "ordered_frontier_disk").collect();
        assert_eq!(read[0]["start"], 5, "{read:?}");
        assert_eq!(read.len(), 19, "{read:?}");
        assert!(
            read.iter()
                .all(|e| e["rows"] == 1 && e["bytes"].as_u64().unwrap() > 0)
        );
        let jobs = report["report"]["jobs"].as_array().unwrap();
        assert!(
            jobs.iter()
                .any(|job| job["property"] == "finishes" && job["actual"] == "Holds")
        );
    }
}

#[test]
fn ordered_frontier_disk_keeps_every_stop_before_and_after_the_first_read() {
    let kinds = [
        "timeout",
        "memory",
        "disk",
        "transient",
        "max-millis",
        "interrupt",
    ];
    for workers in ["1", "4", "8"] {
        for (batch, reads_before) in [("2", false), ("6", true)] {
            for kind in kinds {
                if kind == "interrupt" && !cfg!(unix) {
                    continue;
                }
                let extra: &[&str] = if kind == "max-millis" {
                    &["--max-millis", "120000"]
                } else {
                    &[]
                };
                let settings = [
                    ("TALIA_TEST_SPILL_AT_STATES", "12"),
                    ("TALIA_TEST_RESOURCE_STOP_AFTER_BATCH", batch),
                    ("TALIA_TEST_RESOURCE_STOP_KIND", kind),
                ];
                let (_, events) = same(HEAP, workers, "1", extra, &settings);
                let stop = events
                    .iter()
                    .position(|e| e["event"] == "ordered_resource_stop")
                    .unwrap();
                assert_eq!(
                    reads(&events[..stop]) > 0,
                    reads_before,
                    "{workers} {batch} {kind}"
                );
            }
            let cancel = [
                ("TALIA_TEST_SPILL_AT_STATES", "12"),
                ("TALIA_TEST_STOP_AFTER_PUBLICATION_BATCH", batch),
            ];
            let (_, events) = same(HEAP, workers, "1", &[], &cancel);
            assert_eq!(reads(&events) > 0, reads_before, "{workers} cancel {batch}");
        }
        for (states, read) in [("11", false), ("14", true)] {
            let settings = [
                ("TALIA_TEST_SPILL_AT_STATES", "12"),
                ("TALIA_TEST_RESOURCE_STOP_IN_PUBLICATION", states),
                ("TALIA_TEST_RESOURCE_STOP_KIND", "disk"),
            ];
            let (_, events) = same(HEAP, workers, "1", &[], &settings);
            assert_eq!(reads(&events) > 0, read, "{workers} publication {states}");
        }
    }
}

#[test]
fn ordered_frontier_disk_matches_at_a_state_limit_and_at_an_error() {
    for workers in ["1", "4", "8"] {
        let (report, events) = same(
            HEAP,
            workers,
            "1",
            &["--max-states", "11"],
            &[("TALIA_TEST_SPILL_AT_STATES", "8")],
        );
        budget_stops_temporal_jobs(&report, "max_states");
        assert!(reads(&events) > 0, "{workers}");
        let model = "tests/fixtures/batch-publication/expansion-runtime-error.tal";
        for extra in [&[][..], &["--max-states", "14"][..]] {
            let (_, events) = same(
                model,
                workers,
                "1",
                extra,
                &[("TALIA_TEST_SPILL_AT_STATES", "6")],
            );
            assert!(reads(&events) > 0, "{workers} {extra:?}");
        }
    }
}

#[test]
fn ordered_frontier_disk_matches_at_the_default_batch_size() {
    let model = "tests/fixtures/batch-publication/tail-arena.tal";
    for workers in ["1", "4", "8"] {
        let size = 256 * workers.parse::<u64>().unwrap();
        let (report, events) = same(
            model,
            workers,
            &size.to_string(),
            &["--max-states", "80200"],
            &[("TALIA_TEST_SPILL_AT_STATES", "80000")],
        );
        budget_stops_temporal_jobs(&report, "max_states");
        let read: Vec<_> = event(&events, "ordered_frontier_disk").collect();
        for e in &read {
            let span = e["end"].as_u64().unwrap() - e["start"].as_u64().unwrap();
            assert_eq!(e["rows"], span, "{workers}: {e}");
            assert_eq!(e["runs"], 1, "{workers}: one read for the batch: {e}");
        }
        assert_eq!(read[0]["start"], 0, "{workers}");
        assert_eq!(read[0]["rows"], size, "{workers}: {:?}", read[0]);
    }
}

#[test]
fn ordered_frontier_disk_does_not_run_where_it_is_not_eligible() {
    let spill = [("TALIA_TEST_SPILL_AT_STATES", "8")];
    for workers in ["1", "4"] {
        for (extra, settings) in [
            (&[][..], &[][..]),
            (&["--disable-opt", "batch-publication"][..], &spill[..]),
            (&["--deterministic"][..], &spill[..]),
            (&OFF[..], &spill[..]),
        ] {
            let (_, events) = checked(HEAP, workers, "1", false, extra, settings);
            assert_eq!(reads(&events), 0, "{workers} {extra:?}");
            assert_eq!(
                event(&events, "ordered_frontier_disk_drop").count(),
                0,
                "{workers} {extra:?}"
            );
        }
        let (_, events) = checked(
            "tests/fixtures/batch-publication/safety-fingerprint.tal",
            workers,
            "1",
            false,
            &["--fingerprint", "--deterministic"],
            &[("TALIA_TEST_SPILL_AT_STATES", "6")],
        );
        assert!(
            event(&events, "ordered_expansion").next().is_some(),
            "{workers}: not ordered"
        );
        assert!(
            event(&events, "spill").any(|e| e["complete"] == true),
            "{workers}: no spill"
        );
        assert_eq!(reads(&events), 0, "{workers} fingerprint");
    }
}
