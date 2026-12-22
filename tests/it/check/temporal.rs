use crate::support;
use support::*;

#[test]
fn formulas_are_lowered_structurally_and_helpers_do_not_capture_names() {
    let build = compile(parse_file("tests/fixtures/contracts/temporal_equality.tal")).unwrap();
    assert!(!build.source.contains("<=>"));
    let helper = build
        .source
        .split("def_helper ==")
        .nth(1)
        .unwrap()
        .split("\\*")
        .next()
        .unwrap();
    assert!(!helper.contains("def_same("));
    assert!(helper.contains("<>"));
    assert_eq!(build.jobs.len(), 17);
}

#[test]
fn temporal_data_is_rejected_directly_and_through_helpers() {
    for fixture in ["temporal-map", "temporal-helper-map", "temporal-case"] {
        reject_fixture(fixture, "requires a current-state value");
    }
    reject_fixture("temporal-domain", "requires a constant domain");
}

#[test]
fn diagnostics_point_to_the_temporal_argument_at_the_call_site() {
    let error = compile(fixture("invalid/temporal-helper-map"))
        .map(|_| ())
        .unwrap_err();
    assert_eq!(error.span.line, 6);
    assert!(error.message.contains("map value"));
}

#[test]
fn shared_state_helper_graphs_do_not_expand_exponentially() {
    use std::{
        fs,
        process::{Command, Stdio},
        thread,
        time::{Duration, Instant, SystemTime, UNIX_EPOCH},
    };
    let path = std::env::temp_dir().join(format!(
        "talia-helper-{}-{}.tal",
        std::process::id(),
        SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let mut source = String::from("fn h0(n: Int) { n }\n");
    for index in 1..=32 {
        source.push_str(&format!(
            "fn h{index}(n: Int) {{ h{}(n) + h{}(n) }}\n",
            index - 1,
            index - 1
        ));
    }
    source
        .push_str("state x\ninit { x = 0 }\nstep { next {} }\ninvariant result { h32(x) >= 0 }\n");
    source.push_str(include_str!("../../fixtures/stuttering.tal"));
    fs::write(&path, source).unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("validate")
        .arg(&path)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let start = Instant::now();
    loop {
        if child.try_wait().unwrap().is_some() {
            break;
        }
        if start.elapsed() > Duration::from_secs(10) {
            child.kill().unwrap();
            child.wait().unwrap();
            fs::remove_file(&path).unwrap();
            panic!("shared helper analysis exceeded ten seconds");
        }
        thread::sleep(Duration::from_millis(10));
    }
    let output = child.wait_with_output().unwrap();
    fs::remove_file(path).unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
