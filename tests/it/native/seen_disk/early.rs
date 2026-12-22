use super::*;

const EARLY_AT: (&str, &str) = ("TALIA_TEST_SEEN_AT_STATES", "1");
const EARLY_SPILL: (&str, &str) = ("TALIA_TEST_SPILL_AT_STATES", "1");

fn early_settings(entries: &'static str) -> [(&'static str, &'static str); 4] {
    [
        EARLY_SPILL,
        CHUNK,
        EARLY_AT,
        ("TALIA_TEST_SEEN_EARLY", entries),
    ]
}

#[test]
fn an_early_entry_gives_the_report_of_ram() {
    let grid = ["--property", "corner", "--property", "bounded"];
    for mode in ["--fingerprint", "--exact"] {
        for workers in ["1", "4"] {
            for (model, select) in [(GRID, &grid[..]), (REVISIT, &[]), (RING, &[])] {
                let mut args = vec!["--workers", workers, mode];
                args.extend(select);
                let ram = run(model, &args, &[]);
                assert!(ram.events("seen_move").is_empty());
                for entries in ["0", "40"] {
                    let disk = run(model, &args, &early_settings(entries));
                    let name = format!("{model} {mode} workers={workers} early={entries}");
                    let moves = disk.events("seen_move");
                    assert!(!moves.is_empty(), "{name}: no move");
                    for event in &moves {
                        assert_eq!(event["early"], true, "{name}");
                        assert_eq!(event["rule"], "test", "{name}");
                    }
                    assert!(disk.confirmed("candidates") > 0, "{name}: no candidate");
                    assert_eq!(disk.confirmed("late"), disk.confirmed("stored"), "{name}");
                    if model != GRID {
                        assert!(disk.confirmed("late") > 0, "{name}: no late state");
                    }
                    let sweeps = disk.events("seen_sweep");
                    if entries == "0" {
                        assert!(sweeps.is_empty(), "{name}: R was written without a reason");
                    } else {
                        assert!(!sweeps.is_empty(), "{name}: R was never swept");
                        let entry = sweeps
                            .iter()
                            .filter(|event| event["early_entry"] == true)
                            .count();
                        assert_eq!(entry, moves.len(), "{name}");
                    }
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
fn an_early_entry_keeps_the_records_of_the_ring() {
    let args = ["--workers", "1", "--fingerprint"];
    let ram = run(RING, &args, &[]);
    let disk = run(RING, &args, &early_settings("40"));
    assert!(!disk.events("seen_move").is_empty());
    assert_eq!(results(&disk, true), results(&ram, true));
    assert!(disk.report.to_string().contains("eadlock"));
}
