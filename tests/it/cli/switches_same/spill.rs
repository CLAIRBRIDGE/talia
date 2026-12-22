use serde_json::Value;
use std::path::{Path, PathBuf};

pub(super) const SPILL_AT: (&str, &str) = ("TALIA_TEST_SPILL_AT_STATES", "1568");

const REVISIT_MODEL: &str = "tests/fixtures/observe/spill_revisit.tal";
const REVISIT_STATES: u64 = 1600;
const REVISIT_AT: (&str, &str) = (SPILL_AT.0, "200");

pub(super) fn folder(test: &str) -> PathBuf {
    let folder =
        std::env::temp_dir().join(format!("talia-switches-same-{test}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&folder);
    std::fs::create_dir_all(&folder).unwrap();
    folder
}

pub(super) fn events(log: &Path, name: &str) -> Vec<Value> {
    let text = std::fs::read_to_string(log).unwrap();
    text.lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap())
        .filter(|event| event["event"] == name)
        .collect()
}

pub(super) fn assert_spilled(log: &Path, run: &str) {
    let spills = events(log, "spill");
    assert_eq!(spills.len(), 1, "{run}: the run did not spill");
    assert_eq!(spills[0]["complete"], true, "{run}: {}", spills[0]);
    assert_eq!(
        spills[0]["states"].to_string(),
        SPILL_AT.1,
        "{run}: {}",
        spills[0]
    );
    let levels = events(log, "level");
    let last = levels.last().unwrap();
    assert_eq!(last["spilled"], true, "{run}: {last}");
}

fn disk_compares(log: &Path, run: &str) -> u64 {
    let spills = events(log, "spill");
    assert_eq!(spills.len(), 1, "{run}: the run did not spill");
    assert_eq!(spills[0]["complete"], true, "{run}: {}", spills[0]);
    let at = spills[0]["states"].as_u64().unwrap();
    let first: u64 = REVISIT_AT.1.parse().unwrap();
    assert!(
        (first..REVISIT_STATES).contains(&at),
        "{run}: {}",
        spills[0]
    );
    events(log, "level")
        .iter()
        .map(|level| level["disk_compares"].as_u64().unwrap())
        .sum()
}

#[test]
fn the_spill_switch_changes_no_result_when_keys_are_compared_on_disk() {
    let folder = folder("revisit");
    for (workers, exact) in [("1", true), ("2", false)] {
        let run = |name: &str, switch: &[&str]| {
            let log = folder.join(format!("{name}-{workers}.jsonl"));
            let log_name = log.to_string_lossy().into_owned();
            let mut arguments = vec!["--engine", "native", "--workers", workers, "--exact"];
            arguments.extend(["--memory-limit", "64", "--engine-log", log_name.as_str()]);
            arguments.extend(switch);
            let (code, report) = super::run_with(REVISIT_MODEL, &arguments, &[REVISIT_AT]);
            let run = format!("{name}, {workers} workers");
            let compares = disk_compares(&log, &run);
            assert!(compares > 0, "{run}: disk_compares {compares}");
            super::results(code, &report, exact)
        };
        let default = run("default", &[]);
        let switch = run("spill-io", &["--disable-opt", "spill-io"]);
        assert_eq!(
            switch, default,
            "{REVISIT_MODEL} --disable-opt spill-io changes a result at {workers} workers"
        );
    }
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn the_level_disk_switch_changes_no_result() {
    let folder = folder("level-disk");
    let modes: [&[&str]; 2] = [&["--exact"], &[]];
    for ((workers, exact), mode) in [("1", true), ("2", false)]
        .into_iter()
        .flat_map(|run| modes.into_iter().map(move |mode| (run, mode)))
    {
        let run = |name: &str, switch: &[&str]| {
            let log = folder.join(format!("{name}-{workers}-{}.jsonl", mode.len()));
            let log_name = log.to_string_lossy().into_owned();
            let mut arguments = vec!["--engine", "native", "--workers", workers];
            arguments.extend(["--memory-limit", "64", "--engine-log", log_name.as_str()]);
            arguments.extend(mode);
            arguments.extend(switch);
            let (code, report) = super::run_with(REVISIT_MODEL, &arguments, &[REVISIT_AT]);
            let on_disk = events(&log, "level")
                .iter()
                .filter(|level| level.get("read_ms").is_some())
                .count();
            (on_disk, super::results(code, &report, exact))
        };
        let (on_disk, default) = run("default", &[]);
        let (in_ram, switch) = run("level-disk", &["--disable-opt", "level-disk"]);
        assert!(
            on_disk > 0 && in_ram == 0,
            "{mode:?}: {on_disk} and {in_ram} levels on disk"
        );
        assert_eq!(
            switch, default,
            "{REVISIT_MODEL} --disable-opt level-disk changes a result at {workers} workers, {mode:?}"
        );
    }
    let _ = std::fs::remove_dir_all(&folder);
}

#[test]
fn the_direct_io_flag_and_switch_change_no_result() {
    let folder = folder("direct-io");
    let modes: [&[&str]; 2] = [&["--exact"], &[]];
    for ((workers, exact), mode) in [("1", true), ("2", false)]
        .into_iter()
        .flat_map(|run| modes.into_iter().map(move |mode| (run, mode)))
    {
        let run = |name: &str, switch: &[&str]| {
            let log = folder.join(format!("{name}-{workers}-{}.jsonl", mode.len()));
            let log_name = log.to_string_lossy().into_owned();
            let mut arguments = vec!["--engine", "native", "--workers", workers];
            arguments.extend(["--memory-limit", "64", "--engine-log", log_name.as_str()]);
            arguments.extend(mode);
            arguments.extend(switch);
            let (code, report) = super::run_with(REVISIT_MODEL, &arguments, &[REVISIT_AT]);
            let levels = events(&log, "level");
            let direct: Vec<_> = levels
                .iter()
                .filter(|level| level.get("read_ms").is_some())
                .map(|level| level["direct"] == true)
                .collect();
            let choices = events(&log, "optimize_choice");
            let choice = choices
                .iter()
                .find(|choice| choice["setting"] == "direct I/O")
                .map(|choice| (choice["choice"].clone(), choice["decided_by"].clone()));
            (direct, choice, super::results(code, &report, exact))
        };
        let (default_direct, default_choice, default) = run("default", &[]);
        let (direct, direct_choice, flag) = run("flag", &["--direct-io"]);
        let (both, both_choice, both_result) =
            run("both", &["--direct-io", "--disable-opt", "direct-io"]);
        assert!(
            !default_direct.is_empty() && default_direct.iter().all(|&on| !on),
            "{mode:?}: the default run used direct I/O: {default_direct:?}"
        );
        assert!(
            !direct.is_empty() && direct.iter().all(|&on| on == cfg!(target_os = "linux")),
            "{mode:?}: --direct-io: {direct:?}"
        );
        assert!(
            !both.is_empty() && both.iter().all(|&on| !on),
            "{mode:?}: the switch must win over the flag: {both:?}"
        );
        assert_eq!(
            default_choice,
            Some(("off".into(), "default".into())),
            "{mode:?}"
        );
        if cfg!(target_os = "linux") {
            assert_eq!(
                direct_choice,
                Some(("on".into(), "user".into())),
                "{mode:?}"
            );
        }
        assert_eq!(both_choice, Some(("off".into(), "user".into())), "{mode:?}");
        assert_eq!(
            flag, default,
            "--direct-io changes a result at {workers} workers, {mode:?}"
        );
        assert_eq!(
            both_result, default,
            "both flags change a result at {workers} workers, {mode:?}"
        );
    }
    let _ = std::fs::remove_dir_all(&folder);
}
