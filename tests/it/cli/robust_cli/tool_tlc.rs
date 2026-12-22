use super::*;

#[test]
fn tlc_invocation_failures_are_reported_and_cleaned_up() {
    if support::skip_without(
        "TLC jar",
        pinned_jar().is_file(),
        "tlc_invocation_failures_are_reported_and_cleaned_up",
    ) {
        return;
    }
    let temporary = TempDir::new("tlc-failures");
    let java = fake_java(&temporary.0);

    let success = tlc_check(&temporary.0, &java, "success", 5);
    assert!(success.status.success(), "{}", output_text(&success));
    assert_no_check_directories(&temporary.0);

    let crash = tlc_check(&temporary.0, &java, "crash", 5);
    assert_failed_outcome(&crash, "ToolError", "TLC exited with 73");
    assert_no_check_directories(&temporary.0);

    let started = temporary.0.join("timeout-started");
    let timeout = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TMPDIR", &temporary.0)
        .env("TALIA_JAVA", &java)
        .env("TALIA_TLC_JAR", pinned_jar())
        .env("FAKE_MODE", "wait")
        .env("FAKE_STARTED", &started)
        .args(["check", "--engine", "tlc"])
        .arg(fixture())
        .args(["--json", "--no-assumption-check", "--timeout", "1"])
        .output()
        .unwrap();
    assert_failed_outcome(&timeout, "Timeout", "timed out and was terminated");
    assert_no_check_directories(&temporary.0);
    assert_process_stopped(&started);
}

#[test]
fn missing_java_bad_jar_and_missing_apalache_are_tool_errors() {
    if support::skip_without(
        "TLC jar",
        pinned_jar().is_file(),
        "missing_java_bad_jar_and_missing_apalache_are_tool_errors",
    ) {
        return;
    }
    let temporary = TempDir::new("discovery");
    let java = fake_java(&temporary.0);
    let missing_java = tlc_check(
        &temporary.0,
        &temporary.0.join("missing-java"),
        "success",
        5,
    );
    assert_failed_outcome(&missing_java, "ToolError", "from TALIA_JAVA");

    let corrupt = temporary.0.join("corrupt.jar");
    fs::write(&corrupt, b"not a jar").unwrap();
    let bad_jar = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TMPDIR", &temporary.0)
        .env("TALIA_JAVA", &java)
        .env("TALIA_TLC_JAR", &corrupt)
        .args(["check", "--engine", "tlc"])
        .arg(fixture())
        .args(["--json", "--no-assumption-check"])
        .output()
        .unwrap();
    assert_failed_outcome(&bad_jar, "ToolError", "checksum mismatch");

    let missing_apalache = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TMPDIR", &temporary.0)
        .env("TALIA_APALACHE", temporary.0.join("missing-apalache"))
        .args(["check"])
        .arg(fixture())
        .args(["--engine", "apalache", "--json"])
        .output()
        .unwrap();
    assert_failed_outcome(&missing_apalache, "ToolError", "Apalache binary not found");
    assert_no_check_directories(&temporary.0);
}

#[test]
fn sigint_kills_tlc_and_apalache_and_emits_nonmatching_partial_reports() {
    if support::skip_without(
        "TLC jar",
        pinned_jar().is_file(),
        "sigint_kills_tlc_and_apalache_and_emits_nonmatching_partial_reports",
    ) {
        return;
    }
    let temporary = TempDir::new("interrupt");
    let java = fake_java(&temporary.0);
    let apalache = fake_apalache(&temporary.0);
    for (engine, executable) in [("tlc", java.as_path()), ("apalache", apalache.as_path())] {
        let (child, started) = interrupt_check(&temporary, engine, executable);
        wait_for_file(&started);
        // SAFETY: this sends SIGINT to the spawned talia process only.
        assert_eq!(
            unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGINT) },
            0
        );
        let output = child.wait_with_output().unwrap();
        let text = output_text(&output);
        assert_eq!(output.status.code(), Some(130), "{engine}: {text}");
        assert!(
            text.contains("\"actual\":\"ToolError\""),
            "{engine}: {text}"
        );
        assert!(
            text.contains("\"actual\":\"NotChecked\""),
            "{engine}: {text}"
        );
        assert!(
            text.contains("\"reason\":\"interrupted\""),
            "{engine}: {text}"
        );
        assert!(!text.contains("\"matched\":true"), "{engine}: {text}");
        assert_process_stopped(&started);
        assert_no_check_directories(&temporary.0);
    }
}

#[test]
fn sigterm_kills_tlc_process_group() {
    if support::skip_without(
        "TLC jar",
        pinned_jar().is_file(),
        "sigterm_kills_tlc_process_group",
    ) {
        return;
    }
    let temporary = TempDir::new("terminate");
    let java = fake_java(&temporary.0);
    let (child, started) = interrupt_check(&temporary, "tlc", &java);
    wait_for_file(&started);
    // SAFETY: this sends SIGTERM to the spawned talia process only.
    assert_eq!(
        unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGTERM) },
        0
    );
    let output = child.wait_with_output().unwrap();
    assert_interrupted_report(&output, "tlc");
    assert_process_stopped(&started);
    assert_no_check_directories(&temporary.0);
}

#[test]
fn concurrent_checks_of_one_model_use_independent_temporary_directories() {
    if support::skip_without(
        "TLC jar",
        pinned_jar().is_file(),
        "concurrent_checks_of_one_model_use_independent_temporary_directories",
    ) {
        return;
    }
    let temporary = TempDir::new("concurrent");
    let java = fake_java(&temporary.0);
    let spawn = || {
        Command::new(env!("CARGO_BIN_EXE_talia"))
            .env("TMPDIR", &temporary.0)
            .env("TALIA_JAVA", &java)
            .env("TALIA_TLC_JAR", pinned_jar())
            .env("FAKE_MODE", "slow")
            .args(["check", "--engine", "tlc"])
            .arg(fixture())
            .args(["--json", "--no-assumption-check"])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap()
    };
    let first = spawn();
    let second = spawn();
    assert!(first.wait_with_output().unwrap().status.success());
    assert!(second.wait_with_output().unwrap().status.success());
    assert_no_check_directories(&temporary.0);
}
