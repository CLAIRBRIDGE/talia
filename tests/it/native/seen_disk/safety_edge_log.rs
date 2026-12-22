use super::*;

fn edge_log_events(run: &Run) -> usize {
    run.events
        .iter()
        .filter(|event| {
            event["event"] == "edge_level"
                || event["event"]
                    .as_str()
                    .is_some_and(|name| name.starts_with("liveness_"))
        })
        .count()
}

#[test]
fn a_safety_scenario_opens_no_edge_log() {
    let settings = [SPILL_AT, ("TALIA_TEST_SEEN_AT_STATES", "100")];
    for mode in ["--fingerprint", "--exact"] {
        let safe = run(
            GRID,
            &["--scenario", "safe", "--workers", "1", mode],
            &settings,
        );
        assert!(
            !safe.events("seen_move").is_empty(),
            "{mode}: the move is forced"
        );
        assert_eq!(
            edge_log_events(&safe),
            0,
            "{mode}: a safety scenario made liveness data"
        );
        let live = run(
            GRID,
            &["--scenario", "live", "--workers", "1", mode],
            &settings,
        );
        assert!(
            !live.events("edge_level").is_empty(),
            "{mode}: the control writes an edge log"
        );
    }
}
