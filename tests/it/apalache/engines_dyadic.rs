use super::engines::{actual, job};
use crate::support;
use serde_json::Value;
use std::process::Command;

fn check(fixture: &str) -> Value {
    let path = format!("tests/fixtures/libraries/dyadic-sum-{fixture}.tal");
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check", &path, "--engine", "apalache", "--length", "6", "--json",
        ])
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{path}: {error}: {}",
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

mod tool_apalache {
    use super::*;

    #[test]
    fn dyadic_sum_checks_its_requires_and_normalizes_large_denominators() {
        if support::skip_without(
            "Apalache",
            talia::trace::discover_apalache().is_ok(),
            "dyadic_sum_checks_its_requires_and_normalizes_large_denominators",
        ) {
            return;
        }
        let keep = check("keep");
        for property in ["<structural>", "ok", "fine"] {
            assert_eq!(actual(&keep, property), "BoundedHolds", "{keep:#}");
        }
        let breach = check("breach");
        assert_eq!(actual(&breach, "ok"), "ToolError", "{breach:#}");
        assert!(
            job(&breach, "ok")["error"]
                .as_str()
                .is_some_and(|error| error.contains("call to 'dyadic.sum' violates requires")),
            "{breach:#}"
        );
        let large = check("large");
        for property in ["<structural>", "large_sum", "zero_sum"] {
            assert_eq!(actual(&large, property), "BoundedHolds", "{large:#}");
        }
    }
}
