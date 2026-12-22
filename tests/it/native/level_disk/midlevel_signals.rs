use super::*;

fn counts(run: &Run) -> Value {
    serde_json::json!({
        "code": run.code,
        "jobs": run.report["jobs"].as_array().unwrap().iter().map(|job| {
            serde_json::json!({
                "property": job["property"],
                "actual": job["actual"],
                "states": job["states"],
                "transitions": job["transitions"],
            })
        }).collect::<Vec<_>>()
    })
}

#[test]
fn midlevel_resident_pulse_spills_and_preserves_reports() {
    for mode in ["--exact", "--fingerprint"] {
        let args = ["--workers", "1", "--property", "before_end", mode];
        let ram = run(MODEL, &args, &[]);
        let disk = run(
            MODEL,
            &args,
            &[("TALIA_TEST_RESIDENT_AT_EXPANDED", "1"), CHUNK],
        );
        assert_midlevel(&disk);
        assert_eq!(disk.moves[0]["expanded"], 1);
        assert_eq!(disk.moves[0]["remaining"], 7);
        assert_eq!(disk.code, ram.code);
        assert_eq!(normalized(&disk.report), normalized(&ram.report));
        assert_replays(&disk);
    }
}

#[test]
fn midlevel_level_end_preserves_ram_event() {
    for mode in ["--exact", "--fingerprint"] {
        let args = ["--workers", "1", "--property", "before_end", mode];
        let ram = run(MODEL, &args, &[]);
        let disk = run(MODEL, &args, &[MOVE, ("TALIA_TEST_LEVEL_JOIN", "8"), CHUNK]);
        assert!(disk.moves.is_empty(), "{:?}", disk.moves);
        let completed = &disk.levels[0];
        assert_eq!(completed["level"], 0);
        assert_eq!(completed["spilled"], true);
        assert!(completed.get("read_ms").is_none());
        assert!(completed.get("write_ms").is_none());
        assert!(completed.get("chunks").is_none());
        assert!(completed["merge_ms"].as_f64().unwrap() > 0.0);
        assert_eq!(disk.disk_levels[0]["level"], 1);
        assert_eq!(normalized(&disk.report), normalized(&ram.report));
        assert_replays(&disk);
    }
}

#[test]
fn midlevel_four_worker_later_level_preserves_counts_and_replays() {
    let model = "tests/fixtures/level_disk/midlevel_later.tal";
    for mode in ["--exact", "--fingerprint"] {
        let args = ["--workers", "4", "--property", "before_end", mode];
        let ram = run(model, &args, &[]);
        let disk = run(
            model,
            &args,
            &[("TALIA_TEST_RESIDENT_AT_EXPANDED", "65"), CHUNK],
        );
        assert_midlevel(&disk);
        assert_eq!(disk.moves[0]["level"], 1);
        assert_eq!(counts(&disk), counts(&ram));
        assert_replays(&ram);
        assert_replays(&disk);
    }
}

#[test]
fn midlevel_unordered_frontier_preserves_counts_and_replays() {
    for mode in ["--exact", "--fingerprint"] {
        let args = [
            "--workers",
            "4",
            "--property",
            "corner",
            "--disable-opt",
            "frontier-order",
            mode,
        ];
        let ram = run(GRID, &args, &[]);
        let disk = run(GRID, &args, &[(SPILL_AT.0, "420"), CHUNK]);
        assert_midlevel(&disk);
        assert!(disk.moves[0]["level"].as_u64().unwrap() > 0);
        assert_eq!(counts(&disk), counts(&ram));
        assert_replays(&ram);
        assert_replays(&disk);
    }
}

#[test]
fn midlevel_max_states_at_join_matches_ram() {
    for mode in ["--exact", "--fingerprint"] {
        let args = [
            "--workers",
            "1",
            "--property",
            "bounded",
            "--max-states",
            "8",
            mode,
        ];
        let ram = run(MODEL, &args, &[]);
        let stopped = run(MODEL, &args, &[MOVE, ("TALIA_TEST_LEVEL_JOIN", "1")]);
        assert!(stopped.moves.is_empty());
        assert!(stopped.disk_levels.is_empty());
        assert_eq!(stopped.code, ram.code);
        assert_eq!(normalized(&stopped.report), normalized(&ram.report));
        assert!(actuals(&stopped).iter().all(|actual| actual != "Holds"));
        assert!(
            stopped.report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .any(|job| job["incomplete"]["budget"] == "max_states")
        );
    }
}
