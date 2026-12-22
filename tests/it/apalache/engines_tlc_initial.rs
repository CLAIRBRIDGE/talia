use super::engines::{actual, check, job, tools_available};

fn contract(name: &str) -> String {
    format!("tests/fixtures/contracts/{name}.tal")
}

fn assert_initial_counterexample(fixture: &str, property: &str) {
    for engine in ["native", "tlc", "parity"] {
        let report = check(&contract(fixture), engine);
        assert_eq!(
            actual(&report, property),
            "Counterexample",
            "{fixture} {engine}: {report:#}"
        );
        if engine == "tlc" {
            let trace = &job(&report, property)["trace"];
            assert_eq!(
                trace["steps"].as_array().map(Vec::len),
                Some(1),
                "{fixture}: {report:#}"
            );
            assert_eq!(
                job(&report, property)["replay"]["checked"],
                true,
                "{fixture}: {report:#}"
            );
        }
    }
}

mod tool_apalache {
    use super::*;

    #[test]
    fn a_property_false_via_a_derived_value_has_an_initial_counterexample() {
        if tools_available("a_property_false_via_a_derived_value_has_an_initial_counterexample") {
            assert_initial_counterexample("tlc_initial_via_derived", "t");
        }
    }

    #[test]
    fn a_property_false_in_the_first_state_is_a_counterexample_with_a_one_state_trace_on_tlc_and_parity()
     {
        let test = "a_property_false_in_the_first_state_is_a_counterexample_with_a_one_state_trace_on_tlc_and_parity";
        if !tools_available(test) {
            return;
        }
        for (fixture, property) in [
            ("tlc_initial_conjunction", "t"),
            ("tlc_initial_eventually", "t"),
            ("tlc_initial_disjunction", "t"),
            ("tlc_initial_invariant", "i"),
        ] {
            assert_initial_counterexample(fixture, property);
        }
    }

    #[test]
    fn a_property_false_via_another_property_has_an_initial_counterexample() {
        if tools_available("a_property_false_via_another_property_has_an_initial_counterexample") {
            assert_initial_counterexample("tlc_initial_via_property", "t");
        }
    }
}
