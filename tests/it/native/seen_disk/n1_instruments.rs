use super::*;

const MODEL: &str = "tests/fixtures/live_cov/sweep_trigger.tal";
const SETTINGS: [(&str, &str); 2] = [
    ("TALIA_TEST_SPILL_AT_STATES", "2000"),
    ("TALIA_TEST_MEMORY_PERIOD_MS", "1"),
];

fn number(event: &Value, field: &str) -> f64 {
    event[field]
        .as_f64()
        .unwrap_or_else(|| panic!("no number {field}: {event}"))
}

#[test]
fn the_memory_event_goes_on_after_the_spill_and_names_its_parts() {
    let run = run(MODEL, &["--workers", "2", "--fingerprint"], &SETTINGS);
    let memory = run.events("memory");
    let spill = memory
        .iter()
        .find(|event| event["sample"] == "explicit")
        .expect("the event of the decision to spill");
    let spill_states = spill["states"].as_u64().unwrap();
    let later: Vec<_> = memory
        .iter()
        .filter(|event| {
            event["sample"] == "periodic" && event["states"].as_u64().unwrap() > spill_states
        })
        .collect();
    assert!(
        later.len() >= 3,
        "periodic memory events after the spill at {spill_states} states: {}",
        later.len()
    );
    assert!(
        !run.events("memory_high").is_empty(),
        "no memory_high event"
    );
    for event in memory.iter().copied().chain(run.events("memory_high")) {
        let named = number(event, "estimate")
            + number(event, "evaluator_caches")
            + event["allocator_free"].as_f64().unwrap_or(0.0);
        assert_eq!(number(event, "estimate_named"), named, "{event}");
        assert_eq!(
            number(event, "resident_unnamed"),
            number(event, "resident") - named,
            "{event}"
        );
        assert!(event["unnamed_over_5pct"].is_boolean(), "{event}");
    }
    for event in run.events("memory_high") {
        assert!(number(event, "watch_resident") > 0.0, "{event}");
    }
}

#[test]
fn the_level_event_splits_the_worker_time_into_named_parts() {
    let run = run(MODEL, &["--workers", "2", "--fingerprint"], &SETTINGS);
    let levels = run.events("level");
    assert!(levels.len() > 5, "{} levels", levels.len());
    const NAMED: [&str; 11] = [
        "decode",
        "succ",
        "prepare",
        "admit",
        "publish",
        "check",
        "merge",
        "iter_rest",
        "fetch",
        "loop_tail",
        "tail",
    ];
    let (mut total, mut unnamed) = (0.0, 0.0);
    for level in &levels {
        let worker = number(level, "worker_ms");
        let named: f64 = NAMED
            .iter()
            .map(|part| number(level, &format!("worker_{part}_ms")))
            .sum();
        assert!(
            named <= worker * 1.02 + 1.0,
            "named {named} over worker time {worker}: {level}"
        );
        let sum = named + number(level, "worker_park_ms") + number(level, "worker_unnamed_ms");
        assert!(
            (sum - worker).abs() <= worker * 0.02 + 1.0,
            "{sum} against {worker}: {level}"
        );
        assert_eq!(level["workers"], 2, "{level}");
        total += worker;
        unnamed += number(level, "worker_unnamed_ms");
    }
    assert!(total > 0.0);
    let park: f64 = levels
        .iter()
        .map(|level| number(level, "worker_park_ms"))
        .sum();
    let work: f64 = levels
        .iter()
        .map(|level| {
            number(level, "worker_succ_ms")
                + number(level, "worker_prepare_ms")
                + number(level, "worker_check_ms")
        })
        .sum();
    let cpu: f64 = levels
        .iter()
        .map(|level| number(level, "worker_cpu_ms"))
        .sum();
    let off: f64 = levels
        .iter()
        .map(|level| number(level, "worker_off_cpu_ms"))
        .sum();
    assert!(cpu > 0.0, "no CPU time of the workers");
    assert!(work > cpu * 0.3, "work {work} of CPU time {cpu}");
    assert!(
        (cpu + off - (total - park)).abs() <= (total - park) * 0.05 + 2.0,
        "cpu {cpu} + off {off} against loop time {}",
        total - park
    );
    assert!(
        unnamed < total * 0.15,
        "unnamed {unnamed} of worker time {total}"
    );
}

#[test]
fn the_memory_event_after_the_move_keeps_the_charge_apart_from_the_resident_parts() {
    let mut settings = SETTINGS.to_vec();
    settings.push(("TALIA_TEST_SEEN_AT_STATES", "20000"));
    let run = run(MODEL, &["--workers", "2", "--fingerprint"], &settings);
    let moves = run.events("seen_move");
    assert!(!moves.is_empty(), "the seen set did not move");
    let moved_at = moves[0]["t_ms"].as_f64().unwrap();
    let after: Vec<_> = run
        .events("memory")
        .into_iter()
        .chain(run.events("memory_high"))
        .filter(|event| number(event, "t_ms") > moved_at)
        .collect();
    assert!(
        after.len() >= 3,
        "{} memory events after the move",
        after.len()
    );
    let mut reserved_seen = false;
    for event in &after {
        let (estimate, reserved) = (
            number(event, "estimate"),
            number(event, "estimate_reserved"),
        );
        assert!(reserved <= estimate, "{event}");
        assert_eq!(
            number(event, "estimate_resident"),
            estimate - reserved,
            "{event}"
        );
        assert!(
            number(event, "evaluator_caches_resident") <= number(event, "evaluator_caches"),
            "{event}"
        );
        let named = number(event, "estimate_resident")
            + number(event, "evaluator_caches_resident")
            + event["allocator_free"].as_f64().unwrap_or(0.0)
            + event["program_resident"].as_f64().unwrap_or(0.0);
        assert_eq!(number(event, "named_resident"), named, "{event}");
        assert_eq!(
            number(event, "unnamed_resident"),
            number(event, "resident") - named,
            "{event}"
        );
        assert!(event["unnamed_resident_over_5pct"].is_boolean(), "{event}");
        let parts = event["visited_parts"].as_object().expect("visited_parts");
        assert!(!parts.is_empty(), "{event}");
        let sum: f64 = parts.values().map(|part| part.as_f64().unwrap()).sum();
        assert_eq!(sum, number(event, "visited"), "{event}");
        reserved_seen |= reserved > 0.0;
    }
    assert!(
        reserved_seen,
        "no event after the move had a charge that no page backs"
    );
}

#[test]
fn the_switch_worker_timers_takes_the_worker_fields_out_of_the_level_event() {
    let on = run(MODEL, &["--workers", "2", "--fingerprint"], &SETTINGS);
    let mut args = vec!["--workers", "2", "--fingerprint"];
    args.extend(["--disable-opt", "worker-timers"]);
    let off = run(MODEL, &args, &SETTINGS);
    assert!(
        on.events("level")
            .iter()
            .all(|level| level["worker_ms"].is_number())
    );
    assert!(!off.events("level").is_empty());
    assert!(
        off.events("level")
            .iter()
            .all(|level| level.get("worker_ms").is_none())
    );
    assert_eq!(
        on.report["jobs"].as_array().unwrap().len(),
        off.report["jobs"].as_array().unwrap().len()
    );
    for (a, b) in on.report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .zip(off.report["jobs"].as_array().unwrap())
    {
        assert_eq!(a["actual"], b["actual"]);
        assert_eq!(a["states"], b["states"]);
        assert_eq!(a["transitions"], b["transitions"]);
    }
}
