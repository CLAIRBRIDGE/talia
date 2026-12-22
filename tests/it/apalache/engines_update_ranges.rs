use super::engines::{ENGINES, actual, check, job, tools_available};

fn contract(name: &str) -> String {
    format!("tests/fixtures/contracts/{name}.tal")
}

fn meaning(name: &str) -> String {
    format!("tests/fixtures/meaning/{name}.tal")
}

fn answer(report: &serde_json::Value) -> String {
    let error = job(report, "p")["error"].as_str().unwrap_or_default();
    match error.rsplit_once(": ") {
        Some((_, text)) => text.to_string(),
        None => actual(report, "p"),
    }
}

mod tool_apalache {
    use super::*;

    #[test]
    fn update_arguments_that_the_body_does_not_read_are_evaluated_at_the_call() {
        let test = "update_arguments_that_the_body_does_not_read_are_evaluated_at_the_call";
        if !tools_available(test) {
            return;
        }
        for (fixture, place) in [
            ("lazy_update", "12:15: map lookup key is absent"),
            ("lazy_update_range", "8:15: v is outside its declared range"),
        ] {
            let place = format!("{fixture}.tal:{place}");
            for engine in ENGINES {
                let report = check(&meaning(fixture), engine);
                if engine == "tlc" {
                    assert_eq!(actual(&report, "p"), "Holds", "{report:#}");
                    continue;
                }
                assert_eq!(actual(&report, "p"), "ToolError", "{engine}: {report:#}");
                let error = job(&report, "p")["error"].as_str().unwrap_or_default();
                assert!(error.contains(&place), "{engine}: {place}: {report:#}");
            }
        }
        for engine in ENGINES {
            let update = answer(&check(&meaning("lazy_update_mix"), engine));
            let function = answer(&check(&meaning("lazy_fn_mix"), engine));
            assert_eq!(update, function, "{engine}");
        }
        for twin in ["lazy_update_ok", "lazy_update_unreached"] {
            for engine in ENGINES {
                let holds = if matches!(engine, "native" | "tlc") {
                    "Holds"
                } else {
                    "BoundedHolds"
                };
                let report = check(&meaning(twin), engine);
                assert_eq!(actual(&report, "p"), holds, "{engine}: {report:#}");
            }
        }
    }

    #[test]
    fn update_argument_ranges_are_one_located_error_on_every_engine() {
        let test = "update_argument_ranges_are_one_located_error_on_every_engine";
        if !tools_available(test) {
            return;
        }
        for (fixture, place) in [
            (
                "range_update_argument_violation",
                "9:16: v is outside its declared range",
            ),
            (
                "range_update_set_argument_violation",
                "13:9: s is outside its declared range",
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

    #[test]
    fn update_argument_range_twins_hold_on_every_engine() {
        let test = "update_argument_range_twins_hold_on_every_engine";
        if !tools_available(test) {
            return;
        }
        for engine in ENGINES {
            let report = check(&contract("range_update_argument_holds"), engine);
            let holds = if matches!(engine, "native" | "tlc") {
                "Holds"
            } else {
                "BoundedHolds"
            };
            assert_eq!(actual(&report, "p"), holds, "{engine}: {report:#}");
            assert_eq!(
                actual(&report, "<structural>"),
                holds,
                "{engine}: {report:#}"
            );
        }
    }
}
