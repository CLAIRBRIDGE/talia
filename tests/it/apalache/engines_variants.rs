use super::engines::{ENGINES, actual, check, tools_available};
use crate::support::parse_file;
use serde_json::Value;
use std::process::Command;
use talia::{backend, check as checker};

fn holds(engine: &str) -> &'static str {
    if matches!(engine, "native" | "tlc") {
        "Holds"
    } else {
        "BoundedHolds"
    }
}

const VARIANT_FORMS: [&str; 14] = [
    "<structural>",
    "case_value",
    "pattern_any",
    "pattern_all",
    "pattern_filter",
    "image",
    "member",
    "compared",
    "counted",
    "local",
    "nested",
    "message",
    "message_compared",
    "field",
];

#[test]
fn a_variant_has_its_whole_type_in_the_apalache_text_only() {
    let declarations = parse_file("tests/fixtures/contracts/variants_without_a_typed_name.tal");
    let checked = checker::check(declarations).unwrap();
    let tlc = backend::compile(&checked, "Model").unwrap();
    let source = &tlc.artifacts.source;
    assert!(!source.contains("TaliaVariant_"), "{source}");
    assert!(
        source.contains("[tag |-> \"Option__T0__Some\", value |-> v_n]"),
        "{source}"
    );
    let apalache = backend::compile_apalache(&checked, "Model", Some(1)).unwrap();
    let source = &apalache.artifacts.source;
    for definition in [
        "\\* @type: (Int) => Option__T0__None(Bool) | Option__T0__Some({ value: Int });\n\
         TaliaVariant_Option__T0__Some(",
        "\\* @type: Option__T0__None(Bool) | Option__T0__Some({ value: Int });\n\
         TaliaVariant_Option__T0__None == Variant(\"Option__T0__None\", TRUE)",
        "\\* @type: (Int) => Ping({ id: Int }) | Pong(Bool);\nTaliaVariant_Ping(",
        "\\* @type: Ping({ id: Int }) | Pong(Bool);\nTaliaVariant_Pong == Variant(\"Pong\", TRUE)",
    ] {
        assert!(source.contains(definition), "{definition}: {source}");
    }
    assert!(
        source.contains("(TaliaVariant_Option__T0__Some(v_n) # TaliaVariant_Option__T0__None)"),
        "{source}"
    );
    assert!(
        source.contains("(TaliaVariant_Pong # TaliaVariant_Ping(v_n))"),
        "{source}"
    );
    let definitions = source
        .lines()
        .filter(|line| line.starts_with("TaliaVariant_"))
        .count();
    assert_eq!(definitions, 5, "{source}");
    assert_eq!(source.matches("Variant(\"").count(), 5, "{source}");
}

mod tool_apalache {
    use super::*;

    #[test]
    fn a_field_pattern_over_an_option_literal_has_a_verdict_on_apalache() {
        let test = "a_field_pattern_over_an_option_literal_has_a_verdict_on_apalache";
        talia::test_tools::require_tool("Apalache", talia::trace::discover_apalache(), test);
        let path = "tests/self/refinement/repros/captured_names/model_forms.tal";
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args(["check", path, "--engine", "apalache", "--json"])
            .args(["--property", "case_field", "--property", "any_field"])
            .args(["--length", "3", "--timeout", "120"])
            .args(["--memory-limit", "3072"])
            .output()
            .unwrap();
        let report: Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
            panic!(
                "{path}: {error}: {}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            )
        });
        let mut results = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|job| job["property"] == "case_field" || job["property"] == "any_field")
            .map(|job| {
                [&job["spec"], &job["property"], &job["actual"]]
                    .map(|value| value.as_str().unwrap_or_default().to_string())
                    .join(" ")
            })
            .collect::<Vec<_>>();
        results.sort();
        assert_eq!(
            results,
            [
                "main any_field BoundedHolds",
                "main case_field BoundedHolds",
                "small any_field Counterexample",
                "small case_field Counterexample",
            ],
            "{report:#}"
        );
    }

    #[test]
    fn variants_without_a_typed_name_agree_on_every_engine() {
        if !tools_available("variants_without_a_typed_name_agree_on_every_engine") {
            return;
        }
        let path = "tests/fixtures/contracts/variants_without_a_typed_name.tal";
        for engine in ENGINES {
            let report = check(path, engine);
            for property in VARIANT_FORMS {
                assert_eq!(
                    actual(&report, property),
                    holds(engine),
                    "{engine}: {property}: {report:#}"
                );
            }
            assert_eq!(
                actual(&report, "below_one"),
                "Counterexample",
                "{engine}: {report:#}"
            );
        }
    }
}
