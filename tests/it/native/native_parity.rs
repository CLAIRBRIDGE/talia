use crate::support;

use std::process::{Command, Output};
use talia::trace;

fn check(entry: &str, engine: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            entry,
            "--engine",
            engine,
            "--memory-limit",
            "2048",
            "--timeout",
            "120",
        ])
        .output()
        .unwrap()
}

fn output_text(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

#[test]
fn dependent_empty_step_is_an_allowed_native_deadlock() {
    let output = check(
        "tests/fixtures/parity/native-dependent-empty-step.tal",
        "native",
    );
    let text = output_text(&output);
    assert!(output.status.success(), "{text}");
    assert!(text.contains("1 state, 0 transitions (native)"), "{text}");
    assert!(text.contains("small holds"), "{text}");
}

mod tool_tlc;
