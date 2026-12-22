use super::engines::{ENGINES, actual, check, job, tools_available};

fn contract(name: &str) -> String {
    format!("tests/fixtures/contracts/{name}.tal")
}

mod tool_apalache {
    use super::*;

    #[test]
    fn a_check_in_an_unread_side_of_a_requires_is_not_an_error() {
        let test = "a_check_in_an_unread_side_of_a_requires_is_not_an_error";
        if !tools_available(test) {
            return;
        }
        for engine in ENGINES {
            let report = check(&contract("requires_short_circuit_holds"), engine);
            let holds = if matches!(engine, "native" | "tlc") {
                "Holds"
            } else {
                "BoundedHolds"
            };
            assert_eq!(actual(&report, "p"), holds, "{engine}: {report:#}");
        }
    }

    #[test]
    fn a_requires_reads_its_right_side_where_native_reads_it() {
        let test = "a_requires_reads_its_right_side_where_native_reads_it";
        if !tools_available(test) {
            return;
        }
        for (fixture, place) in [
            (
                "requires_or_division_violation",
                "4:21: division requires a positive divisor",
            ),
            (
                "requires_and_unread_violation",
                "10:20: call to 'f' violates requires",
            ),
        ] {
            let place = format!("{fixture}.tal:{place}");
            for engine in ENGINES {
                let report = check(&contract(fixture), engine);
                assert_eq!(actual(&report, "p"), "ToolError", "{engine}: {report:#}");
                let error = job(&report, "p")["error"].as_str().unwrap_or_default();
                assert!(error.contains(&place), "{engine}: {place}: {report:#}");
            }
        }
    }
}
