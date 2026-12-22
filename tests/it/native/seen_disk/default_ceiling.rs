use super::*;

const DEFAULT: (&str, &str) = ("--memory-limit", "default");
const MIB: u64 = 1024 * 1024;
const ROOMY: (&str, &str) = ("TALIA_TEST_RAM_MB", "4096");
fn tight_ram_mb() -> (u64, Run) {
    const MB: f64 = 1024.0 * 1024.0;
    let probe = run(
        WIDE_EXACT,
        &TIGHT_ARGS,
        &[DEFAULT, ROOMY, SPILL_WIDE, WIDE_CHUNK, SEEN_AT, EARLY_WIDE],
    );
    let field = |event: &Value, name: &str| event[name].as_u64().unwrap_or(0) as f64;
    let sweeps = probe.events("seen_sweep_reserve");
    assert!(
        !sweeps.is_empty(),
        "the probe made no sweep: {}",
        probe.report
    );
    let m = sweeps
        .iter()
        .map(|e| field(e, "current") + field(e, "extra"))
        .fold(0.0, f64::max);
    let p = probe
        .events
        .iter()
        .flat_map(|e| ["resident", "resident_before", "resident_after"].map(|k| field(e, k)))
        .fold(0.0, f64::max);
    let low = m.max(p) / 0.9 + MB;
    let high = m / 0.75;
    assert!(
        low < high,
        "empty window: M = {m} B (largest sweep), P = {p} B (peak resident): RAM must be in [{:.1}, {:.1}) MiB",
        low / MB,
        high / MB
    );
    (((low + high) / 2.0 / MB).round() as u64, probe)
}

const WIDE_EXACT: &str = "tests/fixtures/live_cov/sweep_grid_wide.tal";
const TIGHT_ARGS: [&str; 5] = ["--workers", "1", "--exact", "--recent-states", "250000"];
const SPILL_WIDE: (&str, &str) = ("TALIA_TEST_SPILL_AT_STATES", "100000");
const EARLY_WIDE: (&str, &str) = ("TALIA_TEST_SEEN_EARLY", "250000");
const WIDE_CHUNK: (&str, &str) = if cfg!(target_os = "macos") {
    ("TALIA_TEST_LEVEL_CHUNK", "256")
} else {
    CHUNK
};

const ARGS: [&str; 3] = ["--workers", "1", "--fingerprint"];

#[test]
fn a_default_budget_run_that_crosses_the_move_trigger_moves_and_gives_the_report_of_ram() {
    for mode in ["--fingerprint", "--exact"] {
        for model in [REVISIT, RING] {
            let args = ["--workers", "1", mode];
            let mut ram_args = args.to_vec();
            ram_args.extend(["--disable-opt", "seen-disk"]);
            let ram = run(
                model,
                &ram_args,
                &[DEFAULT, ROOMY, SPILL_AT, CHUNK, SEEN_AT],
            );
            let disk = run(model, &args, &[DEFAULT, ROOMY, SPILL_AT, CHUNK, SEEN_AT]);
            let name = format!("{model} {mode}");
            let note = &disk.report["memory_default"];
            assert_eq!(
                note["disk_use_starts_bytes"].as_u64(),
                Some(3072 * MIB),
                "{name}: {note}"
            );
            assert!(!disk.events("seen_move").is_empty(), "{name}: no move");
            assert!(ram.events("seen_move").is_empty(), "{name}");
            assert_eq!(results(&disk, true), results(&ram, true), "{name}");
        }
    }
}

#[test]
fn an_explicit_limit_run_is_the_same_with_and_without_the_switch() {
    for mode in ["--fingerprint", "--exact"] {
        let on_args = ["--workers", "1", mode];
        let off_args = ["--workers", "1", mode, "--disable-opt", "sweep-ceiling"];
        let settings = [("--memory-limit", "512"), SPILL_AT, CHUNK, SEEN_AT];
        let on = run(RING, &on_args, &settings);
        let off = run(RING, &off_args, &settings);
        assert!(!on.events("seen_move").is_empty(), "{mode}: no move");
        assert!(off.report.get("memory_default").is_none(), "{mode}");
        assert_eq!(results(&on, true), results(&off, true), "{mode}");
    }
}

#[test]
fn with_room_the_switch_changes_no_result_of_a_default_run() {
    let on = run(RING, &ARGS, &[DEFAULT, ROOMY, SPILL_AT, CHUNK, SEEN_AT]);
    let mut off_args = ARGS.to_vec();
    off_args.extend(["--disable-opt", "sweep-ceiling"]);
    let off = run(RING, &off_args, &[DEFAULT, ROOMY, SPILL_AT, CHUNK, SEEN_AT]);
    assert!(!on.events("seen_move").is_empty());
    assert!(!off.events("seen_move").is_empty());
    assert_eq!(results(&on, true), results(&off, true));
}

#[test]
fn a_default_run_whose_sweep_needs_more_than_the_budget_still_moves() {
    let (ram_mb, roomy) = tight_ram_mb();
    let ram = ram_mb.to_string();
    let settings = [
        DEFAULT,
        ("TALIA_TEST_RAM_MB", ram.as_str()),
        SPILL_WIDE,
        WIDE_CHUNK,
        SEEN_AT,
        EARLY_WIDE,
    ];
    let disk = run(WIDE_EXACT, &TIGHT_ARGS, &settings);
    assert!(
        !disk.events("seen_move").is_empty(),
        "no move: {}",
        disk.report
    );
    let sweeps = disk.events("seen_sweep_reserve");
    assert!(
        sweeps.iter().any(|event| {
            let need = event["current"].as_u64().unwrap() + event["extra"].as_u64().unwrap();
            let limit = event["limit"].as_u64().unwrap();
            let ceiling = event["ceiling"].as_u64().unwrap();
            need > limit && need <= ceiling
        }),
        "expected a sweep between budget and stop ceiling: {sweeps:?}"
    );
    assert_eq!(results(&disk, true), results(&roomy, true));
}

#[test]
fn with_the_switch_off_the_ceiling_is_the_budget_and_a_stop_has_the_old_text() {
    let (ram_mb, roomy) = tight_ram_mb();
    let ram = ram_mb.to_string();
    let settings = [
        DEFAULT,
        ("TALIA_TEST_RAM_MB", ram.as_str()),
        SPILL_WIDE,
        WIDE_CHUNK,
        SEEN_AT,
        EARLY_WIDE,
    ];
    let on = run(WIDE_EXACT, &TIGHT_ARGS, &settings);
    let mut off_args = TIGHT_ARGS.to_vec();
    off_args.extend(["--disable-opt", "sweep-ceiling"]);
    let off = run(WIDE_EXACT, &off_args, &settings);
    fn first_sweep(run: &Run) -> &Value {
        let events = run.events("seen_sweep_reserve");
        assert!(!events.is_empty(), "no sweep reserved: {}", run.report);
        events[0]
    }
    let on_sweep = first_sweep(&on);
    let off_sweep = first_sweep(&off);
    let on_ceiling = on_sweep["ceiling"].as_u64().expect("a ceiling");
    let off_ceiling = off_sweep["ceiling"].as_u64().expect("a ceiling");
    assert_eq!(on_ceiling, (ram_mb * 9 / 10) * MIB);
    assert_eq!(off_ceiling, (ram_mb * 3 / 4) * MIB);
    let ratio = off_ceiling as f64 / on_ceiling as f64;
    assert!(
        (ratio - 0.75 / 0.9).abs() < 0.01,
        "ceiling off / on = {ratio}, wanted 0.75 / 0.9"
    );
    let need = off_sweep["current"].as_u64().unwrap() + off_sweep["extra"].as_u64().unwrap();
    assert!(
        need > off_ceiling && need <= on_ceiling,
        "sweep need {need} must lie in ({off_ceiling}, {on_ceiling}]"
    );
    assert_eq!(results(&on, true), results(&roomy, true));
    assert_eq!(off.code, Some(1), "{}", off.report);
    assert!(
        actuals(&off).iter().all(|actual| actual == "ToolError"),
        "{}",
        off.report
    );
    let text = off.report.to_string();
    assert!(
        text.contains("the seen sweep temporary reservation of")
            && text.contains("is over the limit of"),
        "{text}"
    );
}
