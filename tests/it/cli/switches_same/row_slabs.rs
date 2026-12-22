use super::spill::{events, folder};

const EXACT_MODEL: &str = "examples/public/ports/FlashProtocol/model.tal";
const LIVENESS_MODEL: &str = "examples/public/ports/ewd687a/model.tal";
const SPILL_MODEL: &str = "examples/public/ports/byihive/model.tal";
const SPILL_AT: (&str, &str) = ("TALIA_TEST_SPILL_AT_STATES", "1000");
const WATCH_LIMIT: (&str, &str) = ("TALIA_TEST_MEMORY_WATCH_LIMIT_MB", "2048");

fn compare(name: &str, model: &str, mode: &[&str], settings: &[(&str, &str)]) {
    let folder = folder(&format!("row-slabs-{name}"));
    let mut settings = settings.to_vec();
    if !settings.is_empty() {
        settings.push(WATCH_LIMIT);
    }
    let settings = settings.as_slice();
    for workers in ["1", "4"] {
        let run = |switch: &[&str]| {
            let log = folder.join(format!("{}-{workers}.jsonl", switch.len()));
            let log_name = log.to_string_lossy().into_owned();
            let mut arguments = vec!["--engine", "native", "--workers", workers];
            arguments.extend(["--engine-log", log_name.as_str()]);
            arguments.extend(mode);
            arguments.extend(switch);
            let (code, report) = super::run_with(model, &arguments, settings);
            (log, super::results(code, &report, workers == "1"))
        };
        let (log, default) = run(&[]);
        let (_, switch) = run(&["--disable-opt", "row-slabs"]);
        assert_eq!(
            switch, default,
            "{model} --disable-opt row-slabs changes a result at {workers} workers, {mode:?}"
        );
        let memory = events(&log, "memory");
        assert!(
            memory.iter().all(|event| event["slabs"].is_u64()),
            "{name}: {memory:?}"
        );
        if !settings.is_empty() {
            let spills = events(&log, "spill");
            assert_eq!(spills.len(), 1, "{name}, {workers} workers: no spill");
            let spill = &spills[0];
            assert_eq!(spill["complete"], true, "{spill}");
            assert!(
                spill["resident_before"].is_u64() && spill["resident_after"].is_u64(),
                "{spill}"
            );
            if cfg!(unix) {
                assert!(spill["slabs"].as_u64().unwrap() > 0, "{spill}");
            }
        }
    }
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn the_row_slabs_switch_changes_no_result_of_an_exact_search() {
    compare("exact", EXACT_MODEL, &["--exact"], &[]);
}

#[test]
fn the_row_slabs_switch_changes_no_result_of_a_liveness_check() {
    compare(
        "liveness",
        LIVENESS_MODEL,
        &["--scenario", "mc_ewd687a"],
        &[],
    );
}

#[test]
fn the_row_slabs_switch_changes_no_result_of_a_search_that_spills() {
    compare(
        "spill",
        SPILL_MODEL,
        &["--exact", "--memory-limit", "64"],
        &[SPILL_AT],
    );
}
