use super::*;

const HANOI: &str = "examples/public/ports/tower_of_hanoi/model.tal";

#[test]
fn several_workers_give_the_counts_and_verdicts_of_ram() {
    let grid = ["--property", "corner", "--property", "bounded"];
    let filter = match std::env::var("TALIA_TEST_STORAGE_FILTER_ARM").as_deref() {
        Ok("off") | Err(std::env::VarError::NotPresent) => false,
        Ok("a") => true,
        arm => panic!("invalid storage filter arm: {arm:?}"),
    };
    let mut direct = 0;
    for workers in ["4", "8", "12"] {
        for (model, select) in [(GRID, &grid[..]), (REVISIT, &[]), (RING, &[]), (HANOI, &[])] {
            let mut args = vec!["--workers", workers, "--fingerprint"];
            args.extend(select);
            let ram = run(model, &args, &[]);
            let disk = run(model, &args, &[SPILL_AT, CHUNK, SEEN_AT]);
            let name = format!("{model} at {workers} workers");
            assert_moved(&disk, &name, model != GRID);
            assert_eq!(results(&disk, false), results(&ram, false), "{name}");
            if filter {
                args.push("--seen-filter-direct");
                let active = run(
                    model,
                    &args,
                    &[SPILL_AT, CHUNK, SEEN_AT, ("--seen-filter-entries", "8192")],
                );
                assert!(!active.events("seen_move").is_empty(), "{name}");
                assert_eq!(results(&active, false), results(&ram, false), "{name}");
                direct += active
                    .events("filter_direct")
                    .iter()
                    .map(|event| event["stored"].as_u64().unwrap())
                    .sum::<u64>();
            } else {
                assert!(disk.events("filter_direct").is_empty(), "{name}");
                assert!(disk.events("filter_join").is_empty(), "{name}");
            }
        }
    }
    assert_eq!(direct > 0, filter);
    eprintln!("multi-worker filter arm: {filter}; direct rows: {direct}");
}

#[test]
fn the_hanoi_port_gives_the_report_of_ram_at_one_worker() {
    let args = ["--workers", "1", "--fingerprint"];
    let ram = run(HANOI, &args, &[]);
    let disk = run(HANOI, &args, &[SPILL_AT, CHUNK, SEEN_AT]);
    assert_moved(&disk, "hanoi", true);
    assert_eq!(results(&disk, true), results(&ram, true));
    let encoding = disk.events("incremental_encoding");
    let total = |field: &str| {
        encoding
            .iter()
            .map(|event| event[field].as_u64().unwrap())
            .sum::<u64>()
    };
    let successors = total("successors");
    let materialized = total("materialized");
    let bytes = total("materialized_bytes");
    let classifications = total("classification_lookups");
    assert_eq!(
        successors > 0,
        !super::super::incremental_encoding_disabled_for_fixture()
    );
    eprintln!(
        "CLI incremental: successors={successors} materialized={materialized} bytes={bytes} classifications={classifications}"
    );
    assert!(
        actuals(&ram)
            .iter()
            .any(|actual| actual == "Counterexample")
    );
}
