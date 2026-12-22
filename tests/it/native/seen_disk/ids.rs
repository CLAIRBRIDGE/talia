use super::*;

const MULTI: &str = "tests/fixtures/seen_disk/multi_init.tal";

fn ids_settings(sweep_at: &'static str) -> [(&'static str, &'static str); 5] {
    [
        ("TALIA_TEST_SPILL_AT_STATES", "1"),
        CHUNK,
        ("TALIA_TEST_SEEN_AT_STATES", "1"),
        ("TALIA_TEST_SEEN_EARLY", sweep_at),
        ("TALIA_TEST_SEEN_IDS", "check"),
    ]
}

fn refused(run: &Run) -> bool {
    actuals(run).iter().any(|actual| actual == "ToolError")
}

#[test]
fn every_state_has_the_id_that_phase_b_gave_it() {
    let grid = ["--property", "corner", "--property", "bounded"];
    for mode in ["--fingerprint", "--exact"] {
        for workers in ["1", "4"] {
            for (model, select) in [(GRID, &grid[..]), (MULTI, &[])] {
                let mut args = vec!["--workers", workers, mode];
                args.extend(select);
                let ram = run(model, &args, &[]);
                assert!(ram.events("id_check").is_empty());
                let states = ram.report["jobs"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .filter_map(|job| job["states"].as_u64())
                    .max()
                    .unwrap();
                for sweep_at in ["0", "20"] {
                    let disk = run(model, &args, &ids_settings(sweep_at));
                    let name = format!("{model} {mode} workers={workers} sweep_at={sweep_at}");
                    assert!(!disk.events("seen_move").is_empty(), "{name}");
                    let checks = disk.events("id_check");
                    assert!(checks.len() > 5, "{name}: {} checks", checks.len());
                    for event in &checks {
                        assert_eq!(event["wrong"], 0, "{name}: {event}");
                        assert_eq!(event["missing"], 0, "{name}: {event}");
                    }
                    let last = checks.last().unwrap()["checked"].as_u64().unwrap();
                    assert!(last >= states, "{name}: {last} IDs for {states} states");
                    assert_eq!(
                        !disk.events("seen_sweep").is_empty(),
                        sweep_at != "0",
                        "{name}"
                    );
                    assert_eq!(
                        results(&disk, workers == "1"),
                        results(&ram, workers == "1"),
                        "{name}"
                    );
                }
            }
        }
    }
}

#[test]
fn ids_and_the_disk_filter_are_refused_with_their_reason() {
    {
        let mode = "--fingerprint";
        let args = [
            "--workers",
            "1",
            mode,
            "--seen-filter-entries",
            "4096",
            "--property",
            "bounded",
        ];
        let disk = run(GRID, &args, &ids_settings("0"));
        assert!(refused(&disk), "{mode}: {}", disk.report);
        let report = disk.report.to_string();
        assert!(report.contains("--seen-filter-entries"), "{mode}: {report}");
        assert!(
            report.contains("Both together are not supported yet"),
            "{mode}: {report}"
        );
        assert!(disk.events("seen_move").is_empty(), "{mode}: moved");
        let plain = run(
            GRID,
            &args,
            &[
                ("TALIA_TEST_SPILL_AT_STATES", "1"),
                CHUNK,
                ("TALIA_TEST_SEEN_AT_STATES", "1"),
                ("TALIA_TEST_SEEN_EARLY", "0"),
            ],
        );
        assert!(
            !plain.events("seen_move").is_empty(),
            "{mode}: {}",
            plain.report
        );
    }
}

#[test]
fn a_damaged_run_of_ids_is_an_error() {
    for mode in ["--fingerprint", "--exact"] {
        for reads in ["pages", "sequence"] {
            let mut settings = ids_settings("20").to_vec();
            settings.push(("TALIA_TEST_SEEN_FAULT", "run-damage"));
            settings.push(("TALIA_TEST_SEEN_READS", reads));
            let disk = run(
                GRID,
                &["--workers", "1", mode, "--property", "bounded"],
                &settings,
            );
            assert!(refused(&disk), "{mode} {reads}: {}", disk.report);
            assert!(
                disk.report.to_string().contains("wrong checksum"),
                "{mode} {reads}: {}",
                disk.report
            );
        }
    }
}

#[test]
fn a_late_state_is_counted_as_stopped_before_its_row_is_appended() {
    let args_for = |workers| {
        [
            "--workers",
            workers,
            "--fingerprint",
            "--property",
            "bounded",
        ]
    };
    for workers in ["1", "4"] {
        let args = args_for(workers);
        let settings = vec![
            ("TALIA_TEST_SPILL_AT_STATES", "1"),
            CHUNK,
            ("TALIA_TEST_SEEN_AT_STATES", "1"),
            ("TALIA_TEST_SEEN_EARLY", "0"),
            ("TALIA_TEST_PUBLICATION_ORDER", "1"),
        ];
        let probe = run(GRID, &args, &settings);
        let stopped: Vec<u64> = probe
            .events("observed_publication")
            .iter()
            .filter(|event| event["path"] == "confirm" && event["stopped"] == true)
            .map(|event| event["id"].as_u64().unwrap())
            .collect();
        assert!(
            stopped.len() > 3,
            "workers={workers}: no late state is stopped by the constraint"
        );
        for id in [
            stopped[0],
            stopped[stopped.len() / 2],
            *stopped.last().unwrap(),
        ] {
            let text = id.to_string();
            let mut with_failure = settings.clone();
            with_failure.push(("TALIA_TEST_FAIL_CONFIRM_PARENT_ID", &text));
            let failed = run(GRID, &args, &with_failure);
            let events: Vec<&Value> = failed
                .events("confirmation_parent_failed")
                .into_iter()
                .filter(|event| event["id"] == id)
                .collect();
            assert_eq!(events.len(), 2, "workers={workers}, id {id}: {events:?}");
            let stopped = events
                .iter()
                .filter(|event| event["constraint_stopped"] == true)
                .count();
            assert_eq!(stopped, 1, "workers={workers}, id {id}: {events:?}");
        }
    }
}
