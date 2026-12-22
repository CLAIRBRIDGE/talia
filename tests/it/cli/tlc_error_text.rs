use crate::support;
use serde_json::Value;
use std::process::Command;

fn tlc(test: &str) -> bool {
    support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
}

fn jobs(model: &str, engine: &str) -> Vec<Value> {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            model,
            "--json",
            "--timeout",
            "120",
            "--engine",
            engine,
        ])
        .args(["--workers", "1"])
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .output()
        .unwrap();
    let report: Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{model} on {engine}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    report["jobs"].as_array().unwrap().clone()
}

mod tool_tlc {
    use super::*;

    #[test]
    fn a_tlc_error_with_no_talia_text_keeps_the_words_of_tlc_without_markers() {
        if tlc("a_tlc_error_with_no_talia_text_keeps_the_words_of_tlc_without_markers") {
            return;
        }
        let tlc = jobs(
            "tests/fixtures/contracts/integer_multiply_overflow.tal",
            "tlc",
        );
        assert!(!tlc.is_empty());
        for job in &tlc {
            assert_eq!(job["actual"], "ToolError", "{job}");
            assert_eq!(job["error"], "Overflow when computing 50000*50000", "{job}");
        }
    }

    #[test]
    fn a_division_in_an_invariant_gives_the_text_of_native_on_tlc() {
        if tlc("a_division_in_an_invariant_gives_the_text_of_native_on_tlc") {
            return;
        }
        for model in [
            "tests/fixtures/tlc-text/invariant_division.tal",
            "tests/fixtures/tlc-text/back`tick/invariant_division.tal",
        ] {
            let native = jobs(model, "native");
            let tlc = jobs(model, "tlc");
            assert_eq!(native.len(), tlc.len(), "{tlc:#?}");
            let expected = format!("Talia {model}:5:15: division requires a positive divisor");
            for (native, tlc) in native.iter().zip(&tlc) {
                assert_eq!(native["property"], tlc["property"], "{tlc}");
                assert_eq!(native["actual"], "ToolError", "{native}");
                assert_eq!(native["error"], expected.as_str(), "{native}");
                assert_eq!(tlc["actual"], "ToolError", "{tlc}");
                assert_eq!(tlc["error"], expected.as_str(), "{tlc}");
            }
        }
    }
}
