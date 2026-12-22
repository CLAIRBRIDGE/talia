use super::forms15::{imported, place, refused};
use super::*;

const QUANT: &str = "\\A or \\E over values whose order in TLC is not their order in Talia, with a body that can reach a place where TLC stops";

#[test]
fn a_scoped_cfg_value_counts_where_it_is_written() {
    refused(
        "MvoScopedQuant",
        "MvoScopedQuant.cfg",
        &place("MvoScopedQuant", "14:20"),
        QUANT,
    );
    imported("MvoScopedQuant", "MvoScopedQuantOk.cfg");
    if !tlc_available("a_scoped_cfg_value_counts_where_it_is_written") {
        return;
    }
    assert_equal(
        "MvoScoped",
        "MvoScoped.cfg",
        &[("Stays", "holds", Some(1)), ("deadlock", "holds", Some(1))],
    );
    assert_equal(
        "MvoScoped",
        "MvoScopedOk.cfg",
        &[("Stays", "violated", None), ("deadlock", "holds", Some(2))],
    );
    assert_equal(
        "MvoScopedQuant",
        "MvoScopedQuantOk.cfg",
        &[("Visit", "violated", None), ("deadlock", "holds", Some(2))],
    );
    assert_equal(
        "MvoLone",
        "MvoLone.cfg",
        &[("PicksB", "holds", Some(1)), ("deadlock", "holds", Some(1))],
    );
}

#[test]
fn a_cfg_string_and_a_model_value_with_one_text_share_one_place() {
    refused(
        "MvoStrQuant",
        "MvoStrQuant.cfg",
        &place("MvoStrQuant", "12:33"),
        QUANT,
    );
    imported("MvoStrQuant", "MvoStrQuantOk.cfg");
    if !tlc_available("a_cfg_string_and_a_model_value_with_one_text_share_one_place") {
        return;
    }
    for cfg in ["MvoStrName.cfg", "MvoStrNameStr.cfg"] {
        assert_equal(
            "MvoStrName",
            cfg,
            &[("PicksB", "holds", Some(1)), ("deadlock", "holds", Some(1))],
        );
    }
    assert_equal(
        "MvoStrName",
        "MvoStrNameOk.cfg",
        &[("PicksB", "holds", Some(1)), ("deadlock", "holds", Some(1))],
    );
    assert_equal(
        "MvoStrQuant",
        "MvoStrQuantOk.cfg",
        &[("Visit", "violated", None), ("deadlock", "holds", Some(2))],
    );
}

#[test]
fn a_trailing_scoped_value_keeps_its_place_in_the_replay_of_a_trace() {
    if !tlc_available("a_trailing_scoped_value_keeps_its_place_in_the_replay_of_a_trace") {
        return;
    }
    assert_equal(
        "MvoTrace",
        "MvoTrace.cfg",
        &[("Inv", "violated", None), ("deadlock", "holds", Some(2))],
    );
}

fn constant_lines(text: &str) -> Vec<String> {
    text.lines()
        .filter(|line| line.contains('=') || line.contains("<-"))
        .map(|line| line.split_whitespace().collect())
        .collect()
}

#[cfg(unix)]
#[test]
fn the_judge_gives_tlc_the_constant_lines_in_the_order_of_the_user() {
    use std::os::unix::fs::PermissionsExt;
    let folder = new_folder("mvo-judge-cfg");
    std::fs::create_dir_all(folder.join("tmp")).unwrap();
    let runner = folder.join("runner.sh");
    std::fs::write(
        &runner,
        r#"#!/bin/sh
case "$1" in
  Java/TLC)
    n=$(ls "$CASE_DIR" | grep -c '^cfg-')
    cp judge.cfg "$CASE_DIR/cfg-$n"
    echo '1 states generated, 1 distinct states found, 0 states left on queue.'
    exit 0 ;;
  *) shift; exec "$@" ;;
esac
"#,
    )
    .unwrap();
    std::fs::set_permissions(&runner, std::fs::Permissions::from_mode(0o700)).unwrap();
    let (tla, cfg) = (fixture("MvoScoped.tla"), fixture("MvoScoped.cfg"));
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            tla.to_str().unwrap(),
            "--cfg",
            cfg.to_str().unwrap(),
            "--engine",
            "parity",
            "--json",
            "--workers",
            "1",
            "--timeout",
            "120",
        ])
        .args(crate::support::tla_flag(&tla))
        .env("TALIA_TEST_JUDGE_RUNNER", &runner)
        .env("CASE_DIR", &folder)
        .env("TMPDIR", folder.join("tmp"))
        .output()
        .unwrap();
    crate::support::remove_kept_import(&output.stderr);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("a test runner replaced the tools"),
        "{stderr}"
    );
    let original = constant_lines(&std::fs::read_to_string(&cfg).unwrap());
    assert_eq!(original, ["None=[MvoScopedM]b", "S={a,b}"]);
    let mut sent = 0;
    for entry in std::fs::read_dir(&folder).unwrap() {
        let path = entry.unwrap().path();
        if path
            .file_name()
            .is_some_and(|name| name.to_string_lossy().starts_with("cfg-"))
        {
            let text = std::fs::read_to_string(&path).unwrap();
            assert_eq!(constant_lines(&text), original, "{text}");
            sent += 1;
        }
    }
    assert!(sent >= 2, "the judge ran TLC {sent} times: {stderr}");
    let _ = std::fs::remove_dir_all(&folder);
}
