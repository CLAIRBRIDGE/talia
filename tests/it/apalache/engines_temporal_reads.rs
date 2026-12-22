use super::engines::{actual, check, job, tools_available};

const ENGINES: [&str; 4] = ["native", "tlc", "symbolic", "parity"];

fn contract(name: &str) -> String {
    format!("tests/fixtures/contracts/{name}.tal")
}

fn holds(engine: &str) -> &'static str {
    if engine == "symbolic" {
        "BoundedHolds"
    } else {
        "Holds"
    }
}

fn check_mixed_quantifier(fixture: &str, expected: &str, place: Option<&str>) {
    for engine in ["tlc", "parity"] {
        let report = check(&contract(fixture), engine);
        let properties = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|job| job["property"] == "t")
            .collect::<Vec<_>>();
        assert_eq!(properties.len(), if engine == "parity" { 2 } else { 1 });
        for property in properties {
            assert_eq!(
                property["actual"], expected,
                "{fixture} {engine}: {report:#}"
            );
            if let Some(place) = place {
                let error = property["error"].as_str().unwrap_or_default();
                assert!(error.contains(place), "{fixture} {engine}: {report:#}");
            }
        }
    }
}

mod tool_apalache {
    use super::*;

    #[test]
    fn a_guard_outside_a_temporal_operator_does_not_protect_the_part_inside_on_every_engine() {
        if !tools_available(
            "a_guard_outside_a_temporal_operator_does_not_protect_the_part_inside_on_every_engine",
        ) {
            return;
        }
        let place = "temporal_guard_split.tal:6:24: division requires a positive divisor";
        for engine in ENGINES {
            let report = check(&contract("temporal_guard_split"), engine);
            assert_eq!(actual(&report, "t"), "ToolError", "{engine}: {report:#}");
            let error = job(&report, "t")["error"].as_str().unwrap_or_default();
            assert!(error.contains(place), "{engine}: {place}: {report:#}");
        }
    }

    #[test]
    fn a_state_predicate_of_a_temporal_property_keeps_its_verdict_on_every_engine() {
        if !tools_available(
            "a_state_predicate_of_a_temporal_property_keeps_its_verdict_on_every_engine",
        ) {
            return;
        }
        for fixture in [
            "temporal_bare_holds",
            "temporal_bare_mixed_holds",
            "temporal_bare_quantifier_holds",
            "temporal_quantified_holds",
        ] {
            for engine in ENGINES {
                let report = check(&contract(fixture), engine);
                assert_eq!(
                    actual(&report, "small"),
                    holds(engine),
                    "{fixture} {engine}: {report:#}"
                );
            }
        }
        for fixture in [
            "temporal_bare_counterexample",
            "temporal_bare_quantifier_counterexample",
            "temporal_quantified_counterexample",
        ] {
            for engine in ENGINES {
                let report = check(&contract(fixture), engine);
                assert_eq!(
                    actual(&report, "small"),
                    "Counterexample",
                    "{fixture} {engine}: {report:#}"
                );
            }
        }
    }

    #[test]
    fn a_guard_protects_a_part_inside_one_state_level_piece_on_every_engine() {
        if !tools_available("a_guard_protects_a_part_inside_one_state_level_piece_on_every_engine")
        {
            return;
        }
        for (fixture, property) in [
            ("temporal_guard_bare", "t"),
            ("temporal_guard_under_always", "t"),
            ("temporal_guard_inv", "i"),
        ] {
            for engine in ENGINES {
                let report = check(&contract(fixture), engine);
                assert_eq!(
                    actual(&report, property),
                    holds(engine),
                    "{fixture} {engine}: {report:#}"
                );
            }
        }
        for engine in ENGINES {
            let report = check(&contract("temporal_guard_under_ev"), engine);
            assert_eq!(
                actual(&report, "t"),
                "Counterexample",
                "{engine}: {report:#}"
            );
        }
    }

    #[test]
    fn an_unguarded_state_predicate_in_a_mixed_quantifier_reports_its_error_on_tlc_and_parity() {
        if !tools_available(
            "an_unguarded_state_predicate_in_a_mixed_quantifier_reports_its_error_on_tlc_and_parity",
        ) {
            return;
        }
        check_mixed_quantifier(
            "temporal_mixed_quantifier_unguarded",
            "ToolError",
            Some(
                "temporal_mixed_quantifier_unguarded.tal:6:33: division requires a positive divisor",
            ),
        );
    }

    #[test]
    fn a_guarded_state_predicate_in_a_mixed_quantifier_holds_on_tlc_and_parity() {
        if !tools_available(
            "a_guarded_state_predicate_in_a_mixed_quantifier_holds_on_tlc_and_parity",
        ) {
            return;
        }
        check_mixed_quantifier("temporal_mixed_quantifier_guarded", "Holds", None);
    }

    #[test]
    fn a_state_predicate_of_a_temporal_property_reports_its_error_in_a_later_state_on_every_engine()
    {
        let test = "a_state_predicate_of_a_temporal_property_reports_its_error_in_a_later_state_on_every_engine";
        if !tools_available(test) {
            return;
        }
        for (fixture, column) in [
            ("temporal_bare_error", 22),
            ("temporal_bare_mixed_error", 22),
            ("temporal_bare_quantifier_error", 40),
            ("temporal_quantified_error", 40),
        ] {
            let place = format!("{fixture}.tal:7:{column}: a is outside its declared range");
            for engine in ENGINES {
                let report = check(&contract(fixture), engine);
                assert_eq!(
                    actual(&report, "small"),
                    "ToolError",
                    "{engine}: {report:#}"
                );
                let error = job(&report, "small")["error"].as_str().unwrap_or_default();
                assert!(error.contains(&place), "{engine}: {place}: {report:#}");
            }
        }
    }
}
