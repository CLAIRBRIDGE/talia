use super::event;
use super::stop_path::{
    BROKEN, BUFFER, CUT_TIMEOUT, FINISH_POLL, HOLDS, POLL, job, no_holds, same_result, stop_result,
    stopped,
};
use serde_json::Value;

const KINDS: &str = "tests/fixtures/stop-path/kinds.tal";
const ALWAYS: &str = "tests/fixtures/stop-path/always.tal";
const DEADLOCK: &str = "tests/fixtures/stop-path/deadlock_default.tal";
const TWO: &str = "tests/fixtures/stop-path/two_searches.tal";
const SAFETY_ONLY: &str = "tests/fixtures/stop-path/safety_only.tal";
const SAFETY_HOLDS: &str = "tests/fixtures/stop-path/safety_holds.tal";
const PLAIN_TIMEOUT: &str = "native exploration timed out";

fn timeout_at(place: &str, at: &'static str) -> Vec<(&'static str, &'static str)> {
    stop_at("timeout", place, at)
}

fn stop_at(kind: &'static str, place: &str, at: &'static str) -> Vec<(&'static str, &'static str)> {
    let mut settings = vec![("TALIA_TEST_RESOURCE_STOP_KIND", kind)];
    if place == "finish" {
        settings.extend([("TALIA_TEST_RESOURCE_STOP_IN_FINISH", at), FINISH_POLL]);
    } else {
        settings.extend([("TALIA_TEST_RESOURCE_STOP_IN_LEVEL_END", at), POLL]);
    }
    settings
}

fn jobs(report: &Value) -> &Vec<Value> {
    report["report"]["jobs"].as_array().unwrap()
}

fn reads_liveness(job: &Value) -> bool {
    let property = job["property"].as_str().unwrap();
    property == "reaches_two" || property.ends_with(".fairness")
}

#[test]
fn a_deadline_in_the_last_level_end_keeps_safety_results() {
    for disabled in [false, true] {
        let name = format!("whole levels {disabled}");
        let (complete, events, _) = stopped(HOLDS, disabled, &[], &[POLL]);
        for property in ["bounded", "reaches_two"] {
            assert_eq!(job(&complete, property)["actual"], "Holds", "{complete}");
        }
        assert_eq!(event(&events, "edge_level").count(), 3, "{name}");
        assert_eq!(event(&events, "liveness_seal").count(), 1, "{name}");
        let (report, events, left) = stopped(HOLDS, disabled, &[], &timeout_at("level_end", "3"));
        let ends: Vec<&Value> = event(&events, "edge_level").collect();
        assert_eq!(ends.len(), 3, "{name}: {ends:?}");
        assert_eq!(ends[2]["cut"], true, "{name}");
        let bounded = job(&report, "bounded");
        assert_eq!(bounded["actual"], "Holds", "{name}: {bounded}");
        assert_eq!(bounded["matched"], true, "{name}: {bounded}");
        assert!(bounded["error"].is_null(), "{name}: {bounded}");
        same_result(bounded, job(&complete, "bounded"), &name);
        let temporal = job(&report, "reaches_two");
        assert_eq!(temporal["actual"], "Timeout", "{name}: {temporal}");
        assert_eq!(temporal["error"], CUT_TIMEOUT, "{name}: {temporal}");
        assert_eq!(report["exit"], 1, "{name}");
        assert_eq!(event(&events, "liveness_seal").count(), 0, "{name}");
        assert!(left.is_empty(), "{name}");
    }
}

#[test]
fn a_stop_inside_the_last_level_stays_timeout_for_each_job() {
    let settings = [
        ("TALIA_TEST_RESOURCE_STOP_AFTER_BATCH", "2"),
        ("TALIA_TEST_RESOURCE_STOP_MIN_STATES", "192"),
        ("TALIA_TEST_RESOURCE_STOP_KIND", "timeout"),
        POLL,
        BUFFER,
    ];
    let (report, events, _) = stopped(HOLDS, false, &[], &settings);
    let stop = events
        .iter()
        .position(|event| event["event"] == "ordered_resource_stop")
        .expect("the seam fired");
    assert_eq!(events[stop]["states"], 192, "{}", events[stop]);
    let before = events[..stop]
        .iter()
        .filter(|event| event["event"] == "edge_level")
        .count();
    assert_eq!(before, 2, "the seam fired in the last level");
    for property in ["bounded", "reaches_two"] {
        let result = job(&report, property);
        assert_eq!(result["actual"], "Timeout", "{result}");
        assert_eq!(result["error"], PLAIN_TIMEOUT, "{result}");
    }
    assert_eq!(event(&events, "liveness_finish").count(), 0);
    assert_eq!(report["exit"], 1);
}

#[test]
fn a_cut_keeps_each_job_that_reads_no_liveness_fact() {
    for graph in [false, true] {
        let extra: &[&str] = if graph { &["--graph"] } else { &[] };
        let (plain, _, _) = stopped(KINDS, false, extra, &[]);
        if graph {
            assert!(
                plain["report"]["graph"].is_object(),
                "complete capture: {plain}"
            );
            assert!(plain["report"]["graph_omitted"].is_null(), "{plain}");
        }
        assert!(
            jobs(&plain)
                .iter()
                .any(|job| job["property"].as_str().unwrap().ends_with(".fairness")),
            "the refinement has a fairness job: {plain}"
        );
        for (place, at) in [("finish", "1"), ("finish", "2"), ("level_end", "3")] {
            let name = format!("{place} {at} graph {graph}");
            let (report, events, _) = stopped(KINDS, false, extra, &timeout_at(place, at));
            assert_eq!(event(&events, "liveness_seal").count(), 0, "{name}");
            assert_eq!(jobs(&report).len(), jobs(&plain).len(), "{name}");
            for result in jobs(&report) {
                let property = result["property"].as_str().unwrap();
                if reads_liveness(result) {
                    assert_eq!(result["actual"], "Timeout", "{name}: {result}");
                    assert_eq!(result["error"], CUT_TIMEOUT, "{name}: {result}");
                } else {
                    same_result(result, job(&plain, property), &format!("{name} {property}"));
                }
            }
            assert_eq!(report["exit"], 1, "{name}");
            if graph {
                assert!(report["report"]["graph"].is_null(), "{name}: {report}");
                assert_eq!(report["report"]["graph_omitted"], "incomplete", "{name}");
            }
        }
    }
}

#[test]
fn a_time_budget_cut_keeps_each_job_that_reads_no_liveness_fact() {
    let (plain, _, _) = stopped(KINDS, false, &["--graph"], &[]);
    for (place, at) in [("finish", "1"), ("finish", "2"), ("level_end", "3")] {
        let name = format!("{place} {at}");
        let (report, events, _) = stopped(
            KINDS,
            false,
            &["--graph", "--max-millis", "600000"],
            &stop_at("max-millis", place, at),
        );
        assert_eq!(event(&events, "liveness_seal").count(), 0, "{name}");
        assert_eq!(jobs(&report).len(), jobs(&plain).len(), "{name}");
        let mut budget_details = 0;
        for result in jobs(&report) {
            let property = result["property"].as_str().unwrap();
            if reads_liveness(result) {
                assert_eq!(result["actual"], "NotChecked", "{name}: {result}");
                budget_details += usize::from(!result["incomplete"].is_null());
            } else {
                same_result(result, job(&plain, property), &format!("{name} {property}"));
            }
        }
        assert!(budget_details >= 1, "{name}: {report}");
        assert_eq!(report["exit"], 1, "{name}");
        assert!(report["report"]["graph"].is_null(), "{name}: {report}");
        assert_eq!(report["report"]["graph_omitted"], "incomplete", "{name}");
    }
}

#[test]
fn a_cut_keeps_a_recorded_always_violation_with_its_stop_note() {
    for (place, at) in [("finish", "1"), ("level_end", "3")] {
        let name = format!("{place} {at}");
        let (report, _, _) = stopped(ALWAYS, false, &[], &timeout_at(place, at));
        let always = job(&report, "below_two");
        assert_eq!(always["actual"], "Counterexample", "{name}: {always}");
        assert!(!always["trace"].is_null(), "{name}: {always}");
        assert_eq!(always["matched"], false, "{name}: {always}");
        assert!(
            always["error"]
                .as_str()
                .is_some_and(|error| error.starts_with("the search stopped at ")),
            "{name}: {always}"
        );
        assert_eq!(job(&report, "reaches_two")["actual"], "Timeout", "{name}");
        assert_eq!(report["exit"], 1, "{name}");
    }
}

#[test]
fn a_cut_after_a_deadlock_runs_no_hint() {
    let (plain, plain_events, _) = stopped(DEADLOCK, false, &[], &[]);
    assert_eq!(job(&plain, "reaches_two")["actual"], "Deadlock", "{plain}");
    let hints: Vec<_> = event(&plain_events, "deadlock_liveness_hint").collect();
    assert_eq!(hints.len(), 1, "complete search: {plain_events:?}");
    assert_eq!(hints[0]["property"], "reaches_two");
    let (report, events, _) = stopped(DEADLOCK, false, &[], &timeout_at("finish", "1"));
    assert_eq!(
        event(&events, "deadlock_liveness_hint").count(),
        0,
        "cut search must not call the hint: {events:?}"
    );
    let temporal = job(&report, "reaches_two");
    assert_eq!(temporal["actual"], "Deadlock", "{temporal}");
    let reason = temporal["reason"].as_str().unwrap();
    assert!(reason.contains("not checked"), "{temporal}");
    assert!(!reason.contains("holds with allow Deadlock"), "{temporal}");
    assert!(!reason.contains("fails"), "{temporal}");
    assert_eq!(job(&report, "bounded")["actual"], "Deadlock", "{report}");
    assert_eq!(report["exit"], 1);
}

#[test]
fn a_bound_never_holds_and_a_budget_after_the_complete_search_keeps_safety() {
    let settings = timeout_at("finish", "1");
    let (report, events, _) = stopped(HOLDS, false, &["--max-states", "100"], &settings);
    assert_eq!(event(&events, "liveness_finish").count(), 0);
    no_holds(&report, "max-states");
    let settings = [
        ("TALIA_TEST_RESOURCE_STOP_IN_FINISH", "1"),
        ("TALIA_TEST_RESOURCE_STOP_KIND", "max-millis"),
        FINISH_POLL,
    ];
    let (complete, _, _) = stopped(HOLDS, false, &[], &[]);
    for deterministic in [false, true] {
        let mut extra = vec!["--max-millis", "600000"];
        if deterministic {
            extra.push("--deterministic");
        }
        let name = format!("max-millis deterministic {deterministic}");
        let (report, events, _) = stopped(HOLDS, false, &extra, &settings);
        assert_eq!(event(&events, "liveness_seal").count(), 0, "{name}");
        let bounded = job(&report, "bounded");
        assert_eq!(bounded["actual"], "Holds", "{name}: {bounded}");
        same_result(bounded, job(&complete, "bounded"), &name);
        let temporal = job(&report, "reaches_two");
        assert_eq!(temporal["actual"], "NotChecked", "{name}: {temporal}");
        assert_eq!(report["exit"], 1, "{name}");
        let clauses = report["report"]["clauses"].to_string();
        let warnings = report["report"]["warnings"].to_string();
        assert_eq!(
            clauses.contains("stopped by time"),
            deterministic,
            "{name}: {clauses}"
        );
        assert_eq!(
            warnings.contains("clock_not_repeatable"),
            deterministic,
            "{name}: {warnings}"
        );
    }
}

#[test]
fn a_stop_at_first_has_no_cut() {
    let (plain, _, _) = stopped(BROKEN, false, &["--stop-at-first"], &[]);
    let (report, events, _) = stopped(
        BROKEN,
        false,
        &["--stop-at-first"],
        &timeout_at("finish", "1"),
    );
    assert_eq!(event(&events, "liveness_finish").count(), 0);
    assert_eq!(report["report"]["jobs"], plain["report"]["jobs"]);
}

#[test]
fn a_cut_is_per_search() {
    let (report, _, _) = stopped(TWO, false, &[], &timeout_at("level_end", "3"));
    let find = |property: &str, spec: &str| {
        jobs(&report)
            .iter()
            .find(|job| job["property"] == property && job["spec"] == spec)
            .unwrap_or_else(|| panic!("no job {property} in {spec}: {report}"))
    };
    assert_eq!(find("bounded", "first")["actual"], "Holds", "{report}");
    assert_eq!(
        find("reaches_two", "first")["actual"],
        "Timeout",
        "{report}"
    );
    assert_eq!(find("bounded", "second")["actual"], "Holds", "{report}");
    assert_eq!(find("reaches_two", "second")["actual"], "Holds", "{report}");
}

#[test]
fn a_complete_cut_does_not_complete_a_second_stopped_search() {
    let settings = [
        ("TALIA_TEST_RESOURCE_STOP_IN_LEVEL_END", "3"),
        ("TALIA_TEST_RESOURCE_STOP_IN_SECOND_LEVEL_END", "4"),
        ("TALIA_TEST_RESOURCE_STOP_KIND", "timeout"),
        POLL,
    ];
    let (report, events, _) = stopped(TWO, false, &[], &settings);
    let ends: Vec<_> = event(&events, "edge_level").collect();
    assert_eq!(ends.len(), 4, "{events:?}");
    assert_eq!(ends[2]["cut"], true, "{events:?}");
    assert_eq!(ends[3]["cut"], true, "{events:?}");
    assert_eq!(
        event(&events, "ordered_resource_stop").count(),
        2,
        "{events:?}"
    );
    let find = |property: &str, spec: &str| {
        jobs(&report)
            .iter()
            .find(|job| job["property"] == property && job["spec"] == spec)
            .unwrap_or_else(|| panic!("no job {property} in {spec}: {report}"))
    };
    assert_eq!(find("bounded", "first")["actual"], "Holds", "{report}");
    assert_eq!(
        find("reaches_two", "first")["error"],
        CUT_TIMEOUT,
        "{report}"
    );
    for property in ["bounded", "reaches_two", "report_signal"] {
        let result = find(property, "second");
        assert_eq!(result["actual"], "Timeout", "{result}");
        assert_eq!(result["error"], PLAIN_TIMEOUT, "{result}");
        assert_eq!(result["matched"], false, "{result}");
    }
    assert_eq!(report["exit"], 1);
}

#[test]
fn a_memory_stop_in_the_cut_keeps_the_safety_result() {
    let (complete, _, _) = stopped(HOLDS, false, &[], &[]);
    for (place, at) in [("finish", "1"), ("finish", "2"), ("level_end", "3")] {
        let settings = stop_at("memory", place, at);
        let (report, events, _) = stopped(HOLDS, false, &[], &settings);
        let name = format!("{place} {at}");
        assert_eq!(event(&events, "ordered_resource_stop").count(), 1, "{name}");
        assert_eq!(event(&events, "liveness_seal").count(), 0, "{name}");
        let bounded = job(&report, "bounded");
        assert_eq!(bounded["actual"], "Holds", "{name}: {bounded}");
        same_result(bounded, job(&complete, "bounded"), &name);
        let temporal = job(&report, "reaches_two");
        assert_eq!(temporal["actual"], "ToolError", "{name}: {temporal}");
        assert_eq!(temporal["reason"], "memory limit", "{name}: {temporal}");
        assert!(
            temporal["error"]
                .as_str()
                .unwrap()
                .contains("The search was complete"),
            "{name}: {temporal}"
        );
        assert_eq!(report["exit"], 1, "{name}");
    }
}

#[test]
fn a_memory_stop_before_the_search_ends_keeps_no_holds() {
    let settings = stop_at("memory", "level_end", "2");
    let (report, events, _) = stopped(HOLDS, false, &[], &settings);
    let ends: Vec<_> = event(&events, "edge_level").collect();
    assert_eq!(ends.len(), 2, "{events:?}");
    assert_eq!(ends[1]["cut"], true, "{events:?}");
    assert_eq!(event(&events, "liveness_finish").count(), 0);
    no_holds(&report, "memory before the complete search");
    for property in ["bounded", "reaches_two"] {
        let result = job(&report, property);
        assert_eq!(result["actual"], "ToolError", "{result}");
        assert_eq!(result["reason"], "memory limit", "{result}");
    }
    assert_eq!(report["exit"], 1);
}

fn memory_stop_after_safety_search(kind: &str) -> Value {
    let settings = [("TALIA_TEST_MEMORY_BEFORE_REPORT", kind)];
    let (report, events, _) = stopped(SAFETY_HOLDS, false, &[], &settings);
    let search = super::stop_path::position(&events, "search").expect("a complete search");
    let stop = super::stop_path::position(&events, "completed_search_memory_stop").expect(kind);
    assert!(search < stop, "{events:?}");
    assert_eq!(events[search]["incomplete"], false, "{events:?}");
    assert_eq!(events[search]["interrupted"], false, "{events:?}");
    assert_eq!(events[stop]["kind"], kind, "{events:?}");
    assert_eq!(jobs(&report).len(), 2, "{report}");
    report
}

#[test]
fn a_late_memory_stop_exits_zero_when_every_safety_job_holds() {
    let (complete, _, _) = stopped(SAFETY_HOLDS, false, &[], &[]);
    let report = memory_stop_after_safety_search("soft");
    for property in ["<structural>", "bounded"] {
        let result = job(&report, property);
        assert_eq!(result["actual"], "Holds", "{report}");
        same_result(result, job(&complete, property), property);
    }
    assert_eq!(report["exit"], 0, "{report}");
    assert!(
        report["report"]["clauses"]
            .as_array()
            .unwrap()
            .iter()
            .any(|clause| clause == "the run stopped at its memory limit"),
        "{report}"
    );
}

#[test]
fn a_hard_memory_stop_after_a_complete_search_uses_the_short_report() {
    let report = memory_stop_after_safety_search("hard");
    assert_eq!(report["exit"], 1, "{report}");
    for result in jobs(&report) {
        assert_eq!(result["actual"], "ToolError", "{result}");
        assert_eq!(result["reason"], "memory limit", "{result}");
        assert!(result["states"].is_null(), "{result}");
        assert!(result["transitions"].is_null(), "{result}");
        assert!(result["trace"].is_null(), "{result}");
        let error = result["error"].as_str().unwrap();
        assert!(
            error.contains("did not stop before the hard limit of 128 MB"),
            "{result}"
        );
        assert!(error.contains("no job has a result"), "{result}");
    }
}

#[test]
fn a_sigterm_in_the_cut_keeps_safety_results_and_exits_130() {
    if !cfg!(unix) {
        return;
    }
    let (plain, _, _) = stopped(KINDS, false, &[], &[]);
    let settings = [
        ("TALIA_TEST_RESOURCE_STOP_IN_FINISH", "1"),
        ("TALIA_TEST_RESOURCE_STOP_KIND", "sigterm"),
        FINISH_POLL,
    ];
    let (report, _, _) = stopped(KINDS, false, &[], &settings);
    for result in jobs(&report) {
        let property = result["property"].as_str().unwrap();
        if reads_liveness(result) {
            assert_eq!(result["actual"], "ToolError", "{result}");
            assert_eq!(result["reason"], "interrupted", "{result}");
        } else {
            same_result(result, job(&plain, property), property);
        }
    }
    stop_result(&report, "sigterm", "sigterm in the cut");
}

#[test]
fn a_sigterm_before_the_report_keeps_safety_results() {
    if !cfg!(unix) {
        return;
    }
    let settings = [("TALIA_TEST_SIGTERM_BEFORE_REPORT", "bounded")];
    let (report, _, _) = stopped(HOLDS, false, &[], &settings);
    assert_eq!(job(&report, "bounded")["actual"], "Holds", "{report}");
    let temporal = job(&report, "reaches_two");
    assert_eq!(temporal["actual"], "ToolError", "{temporal}");
    assert_eq!(temporal["reason"], "interrupted", "{temporal}");
    assert_eq!(report["exit"], 130);
}

#[test]
fn a_sigterm_after_a_safety_only_search_keeps_holds() {
    if !cfg!(unix) {
        return;
    }
    let settings = [("TALIA_TEST_SIGTERM_BEFORE_REPORT", "bounded")];
    for extra in [&[][..], &["--graph"][..]] {
        let (plain, _, _) = stopped(SAFETY_ONLY, false, extra, &[]);
        let (report, _, _) = stopped(SAFETY_ONLY, false, extra, &settings);
        for property in ["bounded", "two_reached"] {
            same_result(job(&report, property), job(&plain, property), property);
        }
        assert_eq!(job(&report, "bounded")["actual"], "Holds", "{report}");
        assert_eq!(job(&report, "two_reached")["actual"], "Witness", "{report}");
        assert_eq!(report["exit"], 130);
    }
}

#[test]
fn a_memory_stop_during_fingerprint_reconstruction_cancels_it() {
    if !cfg!(unix) {
        return;
    }
    let settings = [
        ("TALIA_TEST_SIGTERM_BEFORE_REPORT", "two_reached"),
        ("TALIA_TEST_MEMORY_DURING_RECONSTRUCTION", "1"),
    ];
    let (report, events, _) = stopped(SAFETY_ONLY, false, &[], &settings);
    let stops: Vec<_> = event(&events, "reconstruction_memory_stop").collect();
    assert_eq!(stops.len(), 1, "{events:?}");
    assert_eq!(stops[0]["poll"], 2);
    assert_eq!(
        event(&events, "reconstruction_evaluation_stopped").count(),
        1,
        "initial-state evaluation must observe the delivered memory stop: {events:?}"
    );
    let stopped_at = events
        .iter()
        .position(|event| event["event"] == "reconstruction_evaluation_stopped")
        .expect("initial-state evaluation observed the memory stop");
    let injected_at = events
        .iter()
        .position(|event| event["event"] == "reconstruction_memory_stop")
        .unwrap();
    assert!(stopped_at > injected_at, "{events:?}");
    let result = job(&report, "two_reached");
    assert_eq!(result["actual"], "ToolError", "{report}");
    assert_eq!(result["matched"], false, "{result}");
    assert_eq!(result["reason"], "memory limit", "{result}");
    assert_eq!(
        result["error"], "memory limit reached during trace reconstruction",
        "{result}"
    );
    assert!(result["trace"].is_null(), "{result}");
    assert_eq!(job(&report, "bounded")["actual"], "Holds", "{report}");
    assert_eq!(report["exit"], 1);
}

#[test]
fn a_later_signal_interrupts_the_temporal_report_of_the_stopped_graph_only() {
    if !cfg!(unix) {
        return;
    }
    let settings = [("TALIA_TEST_SIGTERM_BEFORE_REPORT", "report_signal")];
    let (report, events, _) = stopped(TWO, false, &[], &settings);
    assert_eq!(event(&events, "liveness_seal").count(), 2, "{events:?}");
    let mut identities = jobs(&report)
        .iter()
        .map(|result| {
            (
                result["spec"].as_str().unwrap(),
                result["property"].as_str().unwrap(),
            )
        })
        .collect::<Vec<_>>();
    identities.sort_unstable();
    assert_eq!(
        identities,
        [
            ("first", "<structural>"),
            ("first", "bounded"),
            ("first", "reaches_two"),
            ("second", "<structural>"),
            ("second", "bounded"),
            ("second", "reaches_two"),
            ("second", "report_signal"),
        ],
        "{report}"
    );
    for result in jobs(&report) {
        if result["property"] == "reaches_two" && result["spec"] == "second" {
            assert_eq!(result["actual"], "ToolError", "{result}");
            assert_eq!(result["reason"], "interrupted", "{result}");
            assert_eq!(result["matched"], false, "{result}");
            assert_eq!(
                result["error"], "native exploration interrupted by SIGTERM",
                "{result}"
            );
            assert!(result["trace"].is_null(), "{result}");
        } else {
            assert_eq!(result["actual"], "Holds", "{result}");
            assert_eq!(result["matched"], true, "{result}");
            assert!(result["error"].is_null(), "{result}");
            assert!(result["reason"].is_null(), "{result}");
        }
    }
    assert_eq!(report["exit"], 130);
}

#[test]
fn a_sigterm_after_a_stop_at_first_keeps_the_old_rule() {
    if !cfg!(unix) {
        return;
    }
    let settings = [("TALIA_TEST_SIGTERM_BEFORE_REPORT", "below_two")];
    let (report, _, _) = stopped(BROKEN, false, &["--stop-at-first"], &settings);
    let found = job(&report, "below_two");
    assert_eq!(found["actual"], "Counterexample", "{found}");
    assert!(
        found["error"]
            .as_str()
            .is_some_and(|error| error.starts_with("the search stopped at ")),
        "{found}"
    );
    let temporal = job(&report, "reaches_two");
    assert_eq!(temporal["actual"], "ToolError", "{temporal}");
    assert_eq!(report["exit"], 130);
}
