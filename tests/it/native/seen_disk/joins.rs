use super::*;

fn level_ends(run: &Run) -> Vec<u64> {
    run.events("level")
        .iter()
        .map(|event| event["states"].as_u64().unwrap())
        .collect()
}

#[test]
fn exact_mode_moves_at_several_points_with_the_report_of_ram() {
    for workers in ["1", "4"] {
        let traces = workers == "1";
        for model in [REVISIT, RING] {
            let args = ["--workers", workers, "--exact"];
            let ram = run(model, &args, &[]);
            let ends = level_ends(&ram);
            let (mut at_end, mut inside) = (false, false);
            for chunk in ["10000", "3"] {
                for seen_at in ["70", "130"] {
                    let settings = [
                        SPILL_AT,
                        ("TALIA_TEST_LEVEL_CHUNK", chunk),
                        ("TALIA_TEST_SEEN_AT_STATES", seen_at),
                    ];
                    let disk = run(model, &args, &settings);
                    let name = format!("{model} {workers} workers, chunk {chunk}, at {seen_at}");
                    let moves = disk.events("seen_move");
                    assert!(!moves.is_empty(), "{name}");
                    for event in moves {
                        assert_eq!(event["exact"], true, "{name}");
                        let states = event["states"].as_u64().unwrap();
                        at_end |= ends.contains(&states);
                        inside |= !ends.contains(&states);
                    }
                    assert_eq!(results(&disk, traces), results(&ram, traces), "{name}");
                }
            }
            assert!(
                at_end && inside,
                "{model}: a move at a level end and one inside"
            );
        }
    }
}

#[test]
fn a_mid_level_move_halves_the_level_work_budget() {
    for mode in ["--exact", "--fingerprint"] {
        let args = ["--workers", "1", mode];
        let ram = run(REVISIT, &args, &[]);
        let disk = run(
            REVISIT,
            &args,
            &[
                SPILL_AT,
                ("TALIA_TEST_LEVEL_CHUNK", "3"),
                ("TALIA_TEST_SEEN_AT_STATES", "70"),
            ],
        );
        let events = &disk.events;
        let move_index = events
            .iter()
            .position(|event| event["event"] == "seen_move")
            .expect("the seen set must move");
        let before = events[..move_index]
            .iter()
            .rev()
            .find(|event| event["event"] == "level_work_budget" && event["seen_on_disk"] == false)
            .expect("budget before move");
        let after = events[move_index + 1..]
            .iter()
            .find(|event| event["event"] == "level_work_budget" && event["seen_on_disk"] == true)
            .expect("budget after move");
        assert_eq!(
            before["level"], after["level"],
            "move must be inside a level"
        );
        let (before_bytes, after_bytes) = (
            before["bytes"].as_u64().unwrap(),
            after["bytes"].as_u64().unwrap(),
        );
        assert!(
            before_bytes > after_bytes && (3 * before_bytes).abs_diff(4 * after_bytes) <= 4,
            "{before_bytes} {after_bytes}"
        );
        assert_eq!(before["positions"], 3);
        assert_eq!(after["positions"], 3);
        assert_eq!(results(&disk, true), results(&ram, true));
    }
}

#[test]
fn a_partial_chunk_after_the_move_drains_or_stops_incomplete() {
    let args = ["--workers", "1", "--fingerprint"];
    let settings = [
        SPILL_AT,
        ("TALIA_TEST_LEVEL_CHUNK", "7"),
        ("TALIA_TEST_LEVEL_BUDGET", "1"),
        ("TALIA_TEST_SEEN_AT_STATES", "70"),
    ];
    let ram = run(REVISIT, &args, &[]);
    let disk = run(REVISIT, &args, &settings);
    assert!(
        disk.events("level_work_budget").iter().any(|event| {
            event["seen_on_disk"] == true && event["carried"].as_u64().unwrap() > 0
        }),
        "expected a carried suffix after the move"
    );
    assert_eq!(results(&disk, true), results(&ram, true));

    let mut stopped_settings = settings.to_vec();
    stopped_settings.push(("TALIA_TEST_SEEN_STOP", "S:memory"));
    let stopped = run(REVISIT, &args, &stopped_settings);
    let start = stopped
        .events
        .iter()
        .position(|event| event["event"] == "seen_suffix_stop")
        .expect("the carried post-move suffix must reach the forced stop");
    let end = stopped
        .events
        .iter()
        .position(|event| event["event"] == "seen_suffix_stop_end")
        .expect("the stopped suffix must abandon its next-level writer");
    assert!(
        stopped.events[..start]
            .iter()
            .any(|event| event["event"] == "seen_move")
    );
    assert!(end > start);
    assert!(stopped.events[start]["carried"].as_u64().unwrap() > 0);
    assert_eq!(stopped.events[end]["abandoned"], true);
    for field in ["level", "states", "candidate_sequence", "level_next_id"] {
        assert!(stopped.events[start][field].as_u64().is_some(), "{field}");
        assert_eq!(
            stopped.events[start][field], stopped.events[end][field],
            "{field}"
        );
    }
    for field in ["pending_candidates", "pending_parts"] {
        assert_eq!(
            stopped.events[start][field], 0,
            "{field}: workers must be parked"
        );
        assert_eq!(
            stopped.events[end][field], 0,
            "{field}: no candidates after stop"
        );
    }
    let later_publications: Vec<_> = stopped.events[start + 1..]
        .iter()
        .filter(|event| {
            matches!(
                event["event"].as_str(),
                Some(
                    "seen_candidate_segment"
                        | "seen_state_published"
                        | "seen_level_published"
                        | "seen_sweep"
                        | "seen_move"
                )
            )
        })
        .collect();
    assert!(
        later_publications.is_empty(),
        "publication after stop: {later_publications:?}"
    );
    assert_ne!(stopped.code, Some(0));
    assert!(stopped.report.to_string().contains("test stop in phase S"));
    assert!(actuals(&stopped).iter().all(|actual| actual != "Holds"));
}

#[test]
fn the_move_on_resident_memory_gives_the_report_of_ram() {
    let resident = ("TALIA_TEST_RESIDENT_MOVE_AT_STATES", "100");
    for mode in ["--exact", "--fingerprint"] {
        for workers in ["1", "4"] {
            let traces = workers == "1";
            let args = ["--workers", workers, mode];
            let ram = run(REVISIT, &args, &[]);
            let disk = run(REVISIT, &args, &[SPILL_AT, CHUNK, resident]);
            let name = format!("{mode} {workers} workers");
            let rules: Vec<&Value> = disk
                .events("seen_move")
                .iter()
                .map(|event| &event["rule"])
                .collect();
            if cfg!(any(target_os = "linux", target_os = "macos")) {
                assert_eq!(rules, [&Value::from("resident")], "{name}");
            } else {
                assert!(rules.is_empty(), "{name}: {rules:?}");
            }
            assert_eq!(results(&disk, traces), results(&ram, traces), "{name}");
        }
    }
}

#[test]
fn the_trim_does_not_delay_the_move() {
    let moves = |run: &Run| -> Vec<u64> {
        run.events("seen_move")
            .iter()
            .map(|event| event["states"].as_u64().unwrap())
            .collect()
    };
    for mode in ["--exact", "--fingerprint"] {
        for workers in ["1", "4"] {
            let traces = workers == "1";
            let name = format!("{mode} {workers} workers");
            let chunk = if workers == "1" { CHUNK.1 } else { "10000" };
            let settings = [
                SPILL_AT,
                ("TALIA_TEST_LEVEL_CHUNK", chunk),
                ("TALIA_TEST_RESIDENT_MOVE_AT_STATES", "100"),
                ("TALIA_TEST_JOIN_TRIM_STEP", "0"),
            ];
            let on = run(REVISIT, &["--workers", workers, mode], &settings);
            let off_args = ["--workers", workers, mode, "--disable-opt", "join-trim"];
            let off = run(REVISIT, &off_args, &settings);
            if cfg!(all(target_os = "linux", target_env = "gnu")) {
                assert!(
                    on.events("trim").iter().any(|trim| trim["cause"] == "join"),
                    "{name}: no join trim"
                );
            }
            if cfg!(any(target_os = "linux", target_os = "macos")) {
                assert!(!moves(&off).is_empty(), "{name}: no move");
            }
            assert_eq!(moves(&on), moves(&off), "{name}: the move");
            assert_eq!(results(&on, traces), results(&off, traces), "{name}");
        }
    }
}

#[test]
fn a_stopped_join_makes_no_move() {
    let resident = ("TALIA_TEST_RESIDENT_MOVE_AT_STATES", "1");
    let stop = ("TALIA_TEST_SEEN_STOP", "J:memory");
    for mode in ["--exact", "--fingerprint"] {
        for workers in ["1", "4"] {
            let args = ["--workers", workers, mode];
            let name = format!("{mode} {workers} workers");
            let free = run(REVISIT, &args, &[SPILL_AT, CHUNK, resident]);
            if cfg!(any(target_os = "linux", target_os = "macos")) {
                assert!(!free.events("seen_move").is_empty(), "{name}: no move");
            }
            let stopped = run(REVISIT, &args, &[SPILL_AT, CHUNK, resident, stop]);
            assert!(
                stopped.events("seen_move").is_empty(),
                "{name}: a move after the stop"
            );
            assert!(
                stopped.report.to_string().contains("memory limit"),
                "{name}: {}",
                stopped.report
            );
        }
    }
}
