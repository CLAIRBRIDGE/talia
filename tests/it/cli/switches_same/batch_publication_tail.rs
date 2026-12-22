use super::{checked, event};

#[test]
fn batch_publication_state_limit_with_a_spill_matches_whole_levels() {
    let model = "tests/fixtures/batch-publication/tail-claims.tal";
    let extra = ["--max-states", "4200", "--visited-shards", "1"];
    for workers in ["1", "4", "8"] {
        for spill_at in ["1000000", "4000"] {
            let spill = [("TALIA_TEST_SPILL_AT_STATES", spill_at)];
            let (batch, events) = checked(model, workers, "64", false, &extra, &spill);
            let (whole, _) = checked(model, workers, "64", true, &extra, &spill);
            let case = format!("{workers} workers, spill at {spill_at}");
            assert_eq!(batch, whole, "{case}");
            super::budget_stops_temporal_jobs(&batch, "max_states");
            let spills: Vec<_> = event(&events, "spill").collect();
            let spilled = spill_at == "4000";
            assert_eq!(spills.len(), usize::from(spilled), "{case}");
            if spilled {
                assert_eq!(spills[0]["complete"], true, "{case}");
                assert_eq!(spills[0]["states"], 4000, "{case}");
            }
        }
    }
}

#[test]
fn batch_publication_state_limit_keeps_a_level_zero_violation() {
    let model = "tests/fixtures/batch-publication/tail-arena.tal";
    let extra = ["--max-states", "80200"];
    for workers in ["1", "4", "8"] {
        let (batch, _) = checked(model, workers, "256", false, &extra, &[]);
        let (whole, _) = checked(model, workers, "256", true, &extra, &[]);
        assert_eq!(batch, whole, "{workers}");
        super::budget_stops_temporal_jobs(&batch, "max_states");
        let jobs = batch["report"]["jobs"].as_array().unwrap();
        let first = jobs.iter().find(|job| job["property"] == "first").unwrap();
        assert_eq!(first["actual"], "Counterexample", "{first}");
        assert!(!first["trace"].is_null(), "{first}");
    }
}

#[test]
fn batch_publication_state_limit_before_an_expansion_error_wins() {
    let model = "tests/fixtures/batch-publication/tail-arena-rollback.tal";
    let extra = ["--max-states", "80200"];
    for workers in ["1", "4"] {
        let (batch, events) = checked(model, workers, "256", false, &extra, &[]);
        let (whole, _) = checked(model, workers, "256", true, &extra, &[]);
        assert_eq!(batch, whole, "{workers}");
        assert_eq!(
            event(&events, "ordered_level_rollback").count(),
            0,
            "{workers}"
        );
        let jobs = batch["report"]["jobs"].as_array().unwrap();
        let finishes = jobs
            .iter()
            .find(|job| job["property"] == "finishes")
            .unwrap();
        assert_eq!(finishes["actual"], "NotChecked", "{finishes}");
        let first = jobs.iter().find(|job| job["property"] == "first").unwrap();
        assert_eq!(first["actual"], "Counterexample", "{first}");
    }
}
