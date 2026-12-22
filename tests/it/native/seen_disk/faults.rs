use super::*;

type Fault = (
    &'static str,
    &'static [(&'static str, &'static str)],
    &'static str,
);

#[test]
fn phase_b_evaluation_error_stops_publication() {
    let settings = [
        ("TALIA_TEST_SPILL_AT_STATES", "1"),
        ("TALIA_TEST_SEEN_AT_STATES", "2"),
        ("TALIA_TEST_LEVEL_CHUNK", "8"),
        ("--recent-states", "1"),
    ];
    let model = "tests/fixtures/seen_disk/confirm_check_error.tal";
    for mode in ["--exact", "--fingerprint"] {
        let run_property = |property| {
            run(
                model,
                &["--workers", "1", mode, "--property", property],
                &settings,
            )
        };
        let control = run_property("safe");
        assert_eq!(control.code, Some(0), "{mode}: {}", control.report);
        assert_eq!(control.confirmed("stored"), 3, "{mode}");
        assert!(
            control
                .events("seen_sweep")
                .iter()
                .any(|sweep| sweep["states"] == 5),
            "{mode}: a full late batch must trigger a sweep"
        );

        for (property, states) in [("error_first", 3), ("error_last", 5)] {
            let disk = run_property(property);
            let name = format!("{mode}, {property}");
            let jobs = disk.report["jobs"].as_array().unwrap();
            let job = jobs.iter().find(|job| job["property"] == property).unwrap();
            assert_eq!(disk.code, Some(1), "{name}: {}", disk.report);
            assert_eq!(job["actual"], "ToolError", "{name}: {}", disk.report);
            let error = job["error"].as_str().unwrap();
            assert!(
                error.contains("confirm_check_error.tal:"),
                "{name}: {error}"
            );
            assert!(
                error.contains("division requires a positive divisor"),
                "{name}: {error}"
            );
            let moved = disk.events("seen_move");
            assert_eq!(moved.len(), 1, "{name}");
            assert_eq!(moved[0]["states"], 2, "{name}");
            let stopped = disk.events("confirm_stopped");
            assert_eq!(stopped.len(), 1, "{name}");
            assert_eq!(stopped[0]["phase"], "b", "{name}");
            let levels = disk.events("level");
            let last = levels.last().expect("the stopped level must be reported");
            assert_eq!(last["level"], stopped[0]["level"], "{name}");
            assert_eq!(last["states"], states, "{name}");
            assert!(disk.events("confirm").is_empty(), "{name}");
            assert!(
                disk.events("seen_sweep")
                    .iter()
                    .all(|sweep| sweep["states"] == 2),
                "{name}: phase B must end before a sweep"
            );
        }
    }
}

#[test]
fn a_failed_run_list_allocation_leaves_the_move_unpublished() {
    let settings = [
        SPILL_AT,
        CHUNK,
        SEEN_AT,
        ("TALIA_TEST_SEEN_FAULT", "run-list-allocation:2"),
    ];
    for mode in ["--fingerprint", "--exact"] {
        let disk = run(WIDE, &["--workers", "1", mode], &settings);
        let outcomes = actuals(&disk);
        assert!(!outcomes.is_empty());
        assert!(
            outcomes.iter().all(|value| value == "ToolError"),
            "{mode}: {}",
            disk.report
        );
        assert!(
            disk.report
                .to_string()
                .contains("seen run list allocation failed"),
            "{mode}: {}",
            disk.report
        );
        assert!(disk.events("seen_move").is_empty(), "{mode}");
        assert!(disk.events("seen_sweep").is_empty(), "{mode}");
    }
}

#[test]
fn refused_sweep_reservation_stops_before_publication() {
    let settings = [
        SPILL_AT,
        CHUNK,
        SEEN_AT,
        ("--recent-states", "1"),
        ("TALIA_TEST_SEEN_FAULT", "sweep-reserve"),
    ];
    let model = "tests/fixtures/seen_disk/revisit_small.tal";
    for mode in ["--fingerprint", "--exact"] {
        let disk = run(model, &["--workers", "1", mode], &settings);
        assert!(!disk.events("seen_move").is_empty(), "{mode}");
        assert!(disk.events("seen_sweep").is_empty(), "{mode}");
        assert!(
            actuals(&disk).iter().all(|actual| actual == "ToolError"),
            "{mode}: {}",
            disk.report
        );
        assert!(
            disk.report
                .to_string()
                .contains("seen sweep temporary reservation refused"),
            "{mode}: {}",
            disk.report
        );
    }
}

#[test]
fn phase_b_overlap_reservation_refusal_stops_before_sweep_publication() {
    let settings = [
        SPILL_AT,
        CHUNK,
        SEEN_AT,
        ("--recent-states", "1"),
        ("TALIA_TEST_SEEN_FAULT", "phase-b-reserve"),
    ];
    let model = "tests/fixtures/seen_disk/revisit_small.tal";
    for mode in ["--fingerprint", "--exact"] {
        let disk = run(model, &["--workers", "1", mode], &settings);
        let refusal = disk
            .events
            .iter()
            .position(|event| {
                event["event"] == "seen_phase_b_reserve_refused"
                    && event["phase_b_bytes"].as_u64().is_some_and(|n| n > 0)
            })
            .expect("the phase-B overlap reserve must be refused");
        assert!(
            !disk.events[refusal + 1..]
                .iter()
                .any(|event| event["event"] == "seen_sweep")
        );
        assert!(
            actuals(&disk).iter().all(|actual| actual == "ToolError"),
            "{mode}: {}",
            disk.report
        );
        assert!(
            disk.report
                .to_string()
                .contains("seen phase-B sweep temporary reservation refused"),
            "{mode}: {}",
            disk.report
        );
    }
}

#[test]
fn stopped_sweep_never_resumes_after_publication() {
    let settings = [
        SPILL_AT,
        CHUNK,
        SEEN_AT,
        ("--recent-states", "1"),
        ("TALIA_TEST_SEEN_FAULT", "sweep-rebuild"),
    ];
    let model = "tests/fixtures/seen_disk/revisit_small.tal";
    for mode in ["--fingerprint", "--exact"] {
        let disk = run(model, &["--workers", "1", mode], &settings);
        assert!(!disk.events("seen_move").is_empty(), "{mode}");
        assert!(disk.events("seen_sweep").is_empty(), "{mode}");
        assert!(
            actuals(&disk).iter().all(|actual| actual == "ToolError"),
            "{mode}: {}",
            disk.report
        );
        assert!(
            disk.report
                .to_string()
                .contains("seen sweep stopped before rebuilding R"),
            "{mode}: {}",
            disk.report
        );
    }
}

const FAULTS: &[Fault] = &[
    (
        "run-damage",
        &[("TALIA_TEST_SEEN_READS", "pages")],
        "wrong checksum",
    ),
    (
        "run-damage",
        &[("TALIA_TEST_SEEN_READS", "sequence")],
        "wrong checksum",
    ),
    (
        "run-cut",
        &[("TALIA_TEST_SEEN_READS", "sequence")],
        "were written",
    ),
    (
        "run-cut",
        &[("TALIA_TEST_SEEN_READS", "pages")],
        "is damaged",
    ),
    ("candidate-damage", &[], "wrong checksum"),
    ("drop-segment", &[], "count 3"),
    ("skip-buffer", &[], "count 1"),
    ("drop-candidate", &[], "count 1"),
    ("late-cut", &[], "is damaged"),
    ("late-drop-segment", &[], "count 4"),
    ("level-block", &[], "wrong checksum"),
    ("lose-buffer", &[], "count 1"),
    ("late-shift", &[], "a successor changed"),
    ("sweep-drop", &[], "count 5"),
];

#[test]
fn failed_sweep_publication_stops_before_another_lookup() {
    let settings = [
        SPILL_AT,
        CHUNK,
        SEEN_AT,
        ("--recent-states", "1"),
        ("TALIA_TEST_SEEN_FAULT", "sweep-write"),
    ];
    for mode in ["--fingerprint", "--exact"] {
        let disk = run(WIDE, &["--workers", "1", mode], &settings);
        assert!(!disk.events("seen_move").is_empty(), "{mode}");
        assert!(
            actuals(&disk).iter().all(|actual| actual == "ToolError"),
            "{mode}: {}",
            disk.report
        );
        assert!(
            disk.report
                .to_string()
                .contains("seen sweep publication failed"),
            "{mode}: {}",
            disk.report
        );
    }
}

#[test]
#[cfg(unix)]
fn age_join_failure_or_stop_cannot_publish_unlisted_cache() {
    let model = "tests/fixtures/seen_disk/age_freeze_trace.tal";
    let settings = [
        ("TALIA_TEST_SPILL_AT_STATES", "1"),
        ("TALIA_TEST_LEVEL_CHUNK", "1"),
        ("TALIA_TEST_SEEN_AT_STATES", "2"),
        ("--recent-states", "1"),
    ];
    let limit = Duration::from_secs(20);
    fn bounded(run: &Run) -> &Value {
        run.report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == "bounded")
            .unwrap()
    }
    for mode in ["--fingerprint", "--exact"] {
        let args = ["--workers", "1", mode, "--property", "bounded"];
        let moved_prefix = |run: &Run| {
            let moves = run.events("seen_move");
            assert_eq!(moves.len(), 1, "{mode}");
            assert_eq!(moves[0]["exact"], mode == "--exact", "{mode}");
            assert_eq!(moves[0]["entries"], 66, "{mode}");
            assert_eq!(moves[0]["states"], 66, "{mode}");
        };
        let no_late_publication = |run: &Run| {
            assert!(run.events("confirm").is_empty(), "{mode}");
            assert!(
                run.events("seen_sweep")
                    .iter()
                    .all(|event| event["runs"] == 0 && event["states"] == 66),
                "{mode}"
            );
            assert!(
                run.events("level").iter().all(|event| event["level"] != 2),
                "{mode}"
            );
        };
        let published_late = |run: &Run| {
            let passes = run.events("confirm");
            assert_eq!(passes.len(), 1, "{mode}");
            assert_eq!(passes[0]["level"], 1, "{mode}");
            assert_eq!(passes[0]["stored"], 1, "{mode}");
            let sweeps = run.events("seen_sweep");
            let written: Vec<_> = sweeps.iter().filter(|event| event["runs"] != 0).collect();
            assert_eq!(written.len(), 1, "{mode}");
            assert_eq!(written[0]["runs"], 1, "{mode}");
            assert_eq!(written[0]["states"], 67, "{mode}");
        };
        let control = run_within(model, &args, &settings, limit);
        assert_eq!(bounded(&control)["actual"], "Holds", "{mode}");
        assert_eq!(bounded(&control)["states"], 67, "{mode}");
        assert_eq!(bounded(&control)["transitions"], 196, "{mode}");
        let freeze =
            |event: &Value| event["event"] == "recent_age_rebase" && event["epoch_before"] == 63;
        assert!(control.events.iter().any(freeze), "{mode}");
        moved_prefix(&control);
        published_late(&control);

        let run_at = |fault| run_within(model, &args, &[&settings[..], &[fault]].concat(), limit);
        let failed = run_at(("TALIA_TEST_SEEN_FAULT", "sweep-write"));
        moved_prefix(&failed);
        assert!(failed.events.iter().any(freeze), "{mode}");
        assert_eq!(failed.code, Some(1), "{mode}: {}", failed.report);
        assert_eq!(bounded(&failed)["actual"], "ToolError", "{mode}");
        assert!(
            failed
                .report
                .to_string()
                .contains("seen sweep publication failed"),
            "{mode}"
        );

        assert_eq!(bounded(&failed)["transitions"], 196, "{mode}");
        no_late_publication(&failed);

        for (stop, transitions, earlier_rebase) in
            [("K:interrupt", 130, false), ("K2:interrupt", 195, true)]
        {
            let stopped = run_at(("TALIA_TEST_SEEN_STOP", stop));
            moved_prefix(&stopped);
            if mode == "--fingerprint" {
                let at = stopped
                    .events
                    .iter()
                    .rposition(|event| event["event"] == "seen_flat_sweep_memory")
                    .expect("a stopped flat sweep");
                let (before, after) = stopped.events.split_at(at);
                let last = &after[0];
                assert_eq!(last["phase"], "retain", "{stop}");
                assert_eq!(last["pinned"], 0, "{stop}");
                assert_eq!(last["success"], false, "{stop}");
                assert_eq!(before.iter().any(freeze), earlier_rebase, "{stop}");
                assert!(!after.iter().any(freeze), "{stop}");
            } else {
                assert!(stopped.events.iter().any(freeze), "{mode} {stop}");
            }
            assert_eq!(stopped.code, Some(130), "{mode} {stop}");
            assert_eq!(bounded(&stopped)["actual"], "ToolError", "{mode} {stop}");
            assert_eq!(bounded(&stopped)["reason"], "interrupted", "{mode} {stop}");
            assert_eq!(bounded(&stopped)["states"], 66, "{mode} {stop}");
            assert_eq!(
                bounded(&stopped)["transitions"],
                transitions,
                "{mode} {stop}"
            );
            no_late_publication(&stopped);
        }

        let restored = run_within(model, &args, &settings, limit);
        moved_prefix(&restored);
        published_late(&restored);
        assert_eq!(restored.code, control.code, "{mode}");
        assert_eq!(bounded(&restored), bounded(&control), "{mode}");
        assert!(restored.events.iter().any(freeze), "{mode}");
    }
}

#[test]
fn repeated_decision_token_is_an_engine_error() {
    let settings = [
        SPILL_AT,
        ("TALIA_TEST_LEVEL_CHUNK", "50"),
        SEEN_AT,
        ("TALIA_TEST_SEEN_FAULT", "decision-duplicate-token"),
    ];
    for mode in ["--fingerprint", "--exact"] {
        let disk = run(WIDE, &["--workers", "1", mode], &settings);
        assert!(
            actuals(&disk).iter().all(|actual| actual == "ToolError"),
            "{mode}: {}",
            disk.report
        );
        assert!(
            disk.report.to_string().contains("repeats a token"),
            "{mode}: {}",
            disk.report
        );
    }
}

#[test]
fn each_fault_of_a_seen_file_is_an_engine_error() {
    for (fault, extra, text) in FAULTS {
        let mut settings = vec![SPILL_AT, CHUNK, SEEN_AT, ("TALIA_TEST_SEEN_FAULT", *fault)];
        settings.extend_from_slice(extra);
        let limit = std::time::Duration::from_secs(20);
        let disk = run_within(
            REVISIT,
            &["--workers", "1", "--fingerprint"],
            &settings,
            limit,
        );
        let name = format!("{fault} {extra:?}");
        if *fault != "sweep-drop" {
            assert!(!disk.events("seen_move").is_empty(), "{name}");
        } else {
            let dropped = disk.events("seen_sweep_drop");
            assert_eq!(dropped.len(), 1, "{name}");
            assert_eq!(dropped[0]["after_move"], false, "{name}");
        }
        assert_eq!(
            actuals(&disk),
            ["ToolError", "ToolError", "ToolError"],
            "{name}: {}",
            disk.report
        );
        assert!(
            disk.report.to_string().contains(text),
            "{name}: {}",
            disk.report
        );
    }
    assert_pinned_sweep_drop("--fingerprint", "sweep-drop:2");
}

pub(super) fn assert_pinned_sweep_drop(mode: &str, fault: &str) {
    let model = "tests/fixtures/seen_disk/revisit_small.tal";
    let args = ["--workers", "1", mode];
    let settings = [SPILL_AT, CHUNK, SEEN_AT, ("--recent-states", "3")];
    let limit = Duration::from_secs(20);
    let clean = run_within(model, &args, &settings, limit);
    assert_moved(&clean, mode, true);
    assert_eq!(actuals(&clean), ["Holds", "Holds", "Counterexample"]);
    assert_eq!(clean.events("search")[0]["states"], 441, "{mode}");

    let mut broken_settings = settings.to_vec();
    broken_settings.push(("TALIA_TEST_SEEN_FAULT", fault));
    let broken = run_within(model, &args, &broken_settings, limit);
    assert!(!broken.events("seen_move").is_empty(), "{mode}");
    let dropped = broken.events("seen_sweep_drop");
    assert_eq!(dropped.len(), 1, "{mode}: {}", broken.report);
    assert_eq!(dropped[0]["after_move"], true, "{mode}");
    assert_eq!(dropped[0]["exact"], mode == "--exact", "{mode}");
    assert_eq!(broken.code, Some(1), "{mode}");
    let jobs = broken.report["jobs"].as_array().unwrap();
    assert_eq!(actuals(&broken), ["ToolError", "ToolError", "ToolError"]);
    for job in jobs {
        assert!(
            job["error"].as_str().unwrap().contains("count 5"),
            "{mode}: {job}"
        );
        assert!(job["reason"].is_null(), "{mode}: {job}");
    }

    let restored = run_within(model, &args, &settings, limit);
    assert!(restored.events("seen_sweep_drop").is_empty(), "{mode}");
    assert_eq!(results(&restored, true), results(&clean, true), "{mode}");
}

#[test]
fn a_merged_run_left_out_of_the_list_is_an_engine_error() {
    let settings = [
        SPILL_AT,
        ("TALIA_TEST_LEVEL_CHUNK", "50"),
        SEEN_AT,
        ("--recent-states", "1"),
        ("TALIA_TEST_SEEN_FAULT", "merge-drop-run"),
    ];
    let limit = std::time::Duration::from_secs(20);
    let disk = run_within(WIDE, &["--workers", "1", "--fingerprint"], &settings, limit);
    assert_eq!(disk.code, Some(1));
    assert!(!disk.events("seen_move").is_empty());
    assert!(
        actuals(&disk) == ["ToolError", "ToolError", "ToolError"],
        "{}",
        disk.report
    );
    assert!(
        disk.report.to_string().contains("count 5"),
        "{}",
        disk.report
    );
}

#[test]
fn a_merge_stopped_by_the_disk_limit_keeps_its_inputs() {
    let settings = [
        SPILL_AT,
        ("TALIA_TEST_LEVEL_CHUNK", "50"),
        SEEN_AT,
        ("--recent-states", "1"),
        ("TALIA_TEST_SEEN_FAULT", "merge-disk-limit"),
    ];
    let disk = run(WIDE, &["--workers", "1", "--fingerprint"], &settings);
    let failed = disk.events("seen_merge_failed");
    assert_eq!(failed.len(), 1, "{}", disk.report);
    assert_eq!(failed[0]["inputs_kept"], true);
    let after_failure = disk
        .events
        .iter()
        .skip_while(|event| event["event"] != "seen_merge_failed")
        .skip(1);
    assert!(
        !after_failure
            .into_iter()
            .any(|event| event["event"] == "confirm")
    );
    assert_eq!(disk.code, Some(1));
    assert!(
        actuals(&disk) == ["ToolError", "ToolError", "ToolError"],
        "{}",
        disk.report
    );
    assert!(
        disk.report
            .to_string()
            .contains("spill disk limit reached at a merge")
    );
}

#[test]
fn a_cut_late_segment_is_an_error_during_confirmation() {
    let args = ["--workers", "1", "--fingerprint"];
    let limit = Duration::from_secs(20);
    let settings = [SPILL_AT, CHUNK, SEEN_AT];
    let clean = run_within(REVISIT, &args, &settings, limit);
    assert!(clean.confirmed("late") > 0, "{}", clean.report);
    assert!(actuals(&clean).iter().all(|actual| actual != "ToolError"));

    let [spill, chunk, seen] = settings;
    let disk = run_within(
        REVISIT,
        &args,
        &[spill, chunk, seen, ("TALIA_TEST_SEEN_FAULT", "late-cut")],
        limit,
    );
    assert!(!disk.events("seen_move").is_empty());
    assert_eq!(disk.code, Some(1));
    assert_eq!(actuals(&disk), ["ToolError", "ToolError", "ToolError"]);
    let error = disk.report.to_string();
    assert!(
        error.contains("/late-") && error.contains("is damaged: a read of"),
        "{error}"
    );
}
