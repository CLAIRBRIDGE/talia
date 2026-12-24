use super::*;

fn pinned_jar() -> PathBuf {
    std::env::var_os("TALIA_TLC_JAR")
        .filter(|path| !path.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join(".tools/tla2tools-1.7.4.jar"))
}

fn fake_java(directory: &Path) -> PathBuf {
    let path = directory.join("fake-java");
    write_executable(
        &path,
        r#"#!/bin/sh
if [ "$1" = "-version" ]; then
  echo 'openjdk version "17.0.1"' >&2
  exit 0
fi
done_messages() {
  printf '%s\n' '@!@!@STARTMSG 2193:0 @!@!@' 'Model checking completed. No error has been found.' '@!@!@ENDMSG 2193 @!@!@'
  printf '%s\n' '@!@!@STARTMSG 2186:0 @!@!@' 'Finished in 00s' '@!@!@ENDMSG 2186 @!@!@'
}
case "$FAKE_TLC" in
  complete) done_messages; exit 0 ;;
  oom) echo 'java.lang.OutOfMemoryError: Java heap space'; exit 1 ;;
  killed) done_messages; kill -9 $$ ;;
  no_finish) printf '%s\n' '@!@!@STARTMSG 2193:0 @!@!@' 'Model checking completed. No error has been found.' '@!@!@ENDMSG 2193 @!@!@'; exit 0 ;;
  half) printf '%s\n' '@!@!@STARTMSG 2193:0 @!@!@' 'Model checking comp'; exit 0 ;;
  exit99) done_messages; exit 99 ;;
  unknown_message) printf '%s\n' '@!@!@STARTMSG 9999:1 @!@!@' 'An unknown message' '@!@!@ENDMSG 9999 @!@!@'; done_messages; exit 0 ;;
  nothing) exit 0 ;;
  hang) echo $$ > "$FAKE_PID.new"; mv "$FAKE_PID.new" "$FAKE_PID"; exec sleep 60 ;;
  orphan) sleep 30 </dev/null >/dev/null 2>&1 &
    echo $! > "$FAKE_PID.new"; mv "$FAKE_PID.new" "$FAKE_PID"; done_messages; exit 0 ;;
  *_2115) printf '%s\n' '@!@!@STARTMSG 2115:1 @!@!@' 'No successor from the initial states' '@!@!@ENDMSG 2115 @!@!@' ;;
  *_2253) printf '%s\n' '@!@!@STARTMSG 2253:1 @!@!@' 'The property is a tautology' '@!@!@ENDMSG 2253 @!@!@' ;;
esac
case "$FAKE_TLC" in
  ok_2115) exit 75 ;;
  ok_2253) exit 77 ;;
  killed_*) kill -9 $$ ;;
  exit1_*) exit 1 ;;
esac
exit 3
"#,
    );
    path
}

fn tlc(directory: &Path, java: &Path, deep: &Path, mode: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TMPDIR", directory)
        .env("TALIA_JAVA", java)
        .env("TALIA_TLC_JAR", pinned_jar())
        .env("FAKE_TLC", mode)
        .args([
            "check",
            "--engine",
            "tlc",
            "--json",
            "--no-assumption-check",
        ])
        .args(["--timeout", "30"])
        .arg(deep)
        .output()
        .unwrap()
}

const TERMINAL: &str = "state x: Int\ninit { x = 0 }\naction go {\n  require x > 0\n  next { x' = x + 1 }\n}\nstep { go }\ninvariant ok { x >= 0 }\nspec main {\n  allow Deadlock\n}\n";

const VACUOUS: &str = "state x: Int\ninit { x = 0 }\naction go { next { x' = x } }\nstep { go }\ntemporal vacuous { all id in set.empty() { eventually { x > 0 } } }\nspec main {}\n";

#[test]
fn tlc_cut_after_a_final_message_never_holds() {
    if support::skip_without(
        "TLC jar",
        pinned_jar().is_file(),
        "tlc_cut_after_a_final_message_never_holds",
    ) {
        return;
    }
    let temporary = TempDir::new("tlc-final");
    let java = fake_java(&temporary.0);
    let terminal = model(&temporary.0, "terminal.tal", TERMINAL);
    let control = tlc(&temporary.0, &java, &terminal, "ok_2115");
    assert!(control.status.success(), "{}", text(&control));
    for mode in ["killed_2115", "exit1_2115"] {
        let output = tlc(&temporary.0, &java, &terminal, mode);
        assert_stopped(&output, "ok", "ToolError");
    }
    let vacuous = model(&temporary.0, "vacuous.tal", VACUOUS);
    let control = tlc(&temporary.0, &java, &vacuous, "ok_2253");
    assert!(
        jobs(&control)
            .iter()
            .any(|(name, actual, _)| name == "vacuous" && actual == "Holds"),
        "{}",
        text(&control)
    );
    for mode in ["killed_2253", "exit1_2253"] {
        let output = tlc(&temporary.0, &java, &vacuous, mode);
        assert_stopped(&output, "vacuous", "ToolError");
    }
}

#[test]
fn tlc_stops_never_pass() {
    if support::skip_without("TLC jar", pinned_jar().is_file(), "tlc_stops_never_pass") {
        return;
    }
    let temporary = TempDir::new("tlc");
    let java = fake_java(&temporary.0);
    let deep = model(&temporary.0, "deep.tal", DEEP);
    let complete = tlc(&temporary.0, &java, &deep, "complete");
    assert!(complete.status.success(), "{}", text(&complete));
    for (mode, actual) in [
        ("oom", "Timeout"),
        ("killed", "ToolError"),
        ("no_finish", "ToolError"),
        ("half", "ToolError"),
        ("exit99", "ToolError"),
        ("unknown_message", "ToolError"),
        ("nothing", "ToolError"),
    ] {
        let output = tlc(&temporary.0, &java, &deep, mode);
        assert_stopped(&output, "below_six", actual);
    }
}

#[cfg(target_os = "linux")]
fn running(pid: &str) -> bool {
    fs::read_to_string(format!("/proc/{pid}/stat")).is_ok_and(|stat| {
        !stat
            .rsplit(')')
            .next()
            .is_some_and(|rest| rest.trim_start().starts_with('Z'))
    })
}

#[cfg(target_os = "linux")]
#[test]
fn tlc_child_ends_with_killed_talia() {
    if support::skip_without(
        "TLC jar",
        pinned_jar().is_file(),
        "tlc_child_ends_with_killed_talia",
    ) {
        return;
    }
    let temporary = TempDir::new("orphan");
    let java = fake_java(&temporary.0);
    let deep = model(&temporary.0, "deep.tal", DEEP);
    let pid_file = temporary.0.join("java.pid");
    let mut talia = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TMPDIR", &temporary.0)
        .env("TALIA_JAVA", &java)
        .env("TALIA_TLC_JAR", pinned_jar())
        .env("FAKE_TLC", "hang")
        .env("FAKE_PID", &pid_file)
        .args([
            "check",
            "--engine",
            "tlc",
            "--json",
            "--no-assumption-check",
        ])
        .args(["--timeout", "120"])
        .arg(&deep)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    let started = Instant::now();
    while !pid_file.is_file() {
        assert!(
            started.elapsed() < Duration::from_secs(30),
            "the fake TLC did not start"
        );
        thread::sleep(Duration::from_millis(20));
    }
    let pid = fs::read_to_string(&pid_file).unwrap().trim().to_string();
    talia.kill().unwrap();
    talia.wait().unwrap();
    let killed = Instant::now();
    while running(&pid) {
        if killed.elapsed() > Duration::from_secs(5) {
            // SAFETY: this ends the leftover fake TLC process named by its pid file.
            unsafe { libc::kill(pid.parse().unwrap(), libc::SIGKILL) };
            panic!("the TLC child {pid} outlived a killed talia");
        }
        thread::sleep(Duration::from_millis(20));
    }
}

fn tlc_logged(directory: &Path, mode: &str, timeout: &str, log: &Path, clean: bool) -> Output {
    let java = fake_java(directory);
    let deep = model(directory, "deep.tal", DEEP);
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .env("TMPDIR", directory)
        .env("TALIA_JAVA", &java)
        .env("TALIA_TLC_JAR", pinned_jar())
        .env("FAKE_TLC", mode)
        .env("FAKE_PID", directory.join("left.pid"))
        .args([
            "check",
            "--engine",
            "tlc",
            "--json",
            "--no-assumption-check",
        ])
        .args(["--timeout", timeout])
        .arg("--engine-log")
        .arg(log)
        .arg(&deep);
    if clean {
        command.env("TALIA_REQUIRE_CLEAN_EXIT", "1");
    }
    command.output().unwrap()
}

fn log_events(log: &Path) -> Vec<Value> {
    fs::read_to_string(log)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

#[test]
fn a_process_left_in_the_group_of_tlc_is_reported_at_exit() {
    if support::skip_without(
        "TLC jar",
        pinned_jar().is_file(),
        "a_process_left_in_the_group_of_tlc_is_reported_at_exit",
    ) {
        return;
    }
    for clean in [false, true] {
        let temporary = TempDir::new("left-group");
        let log = temporary.0.join("engine.jsonl");
        let output = tlc_logged(&temporary.0, "orphan", "30", &log, clean);
        let pid: i32 = fs::read_to_string(temporary.0.join("left.pid"))
            .unwrap()
            .trim()
            .parse()
            .unwrap();
        // SAFETY: this ends the process that the fake TLC of this test left behind.
        unsafe { libc::kill(pid, libc::SIGKILL) };
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains("leftover: process group"),
            "{}",
            text(&output)
        );
        if clean {
            assert_eq!(output.status.code(), Some(2), "{}", text(&output));
            assert!(stderr.contains("TALIA_REQUIRE_CLEAN_EXIT=1"), "{stderr}");
        } else {
            assert_eq!(output.status.code(), Some(0), "{}", text(&output));
        }
        let events = log_events(&log);
        assert!(
            events
                .iter()
                .any(|event| event["event"] == "leftover" && event["kind"] == "group"),
            "{events:?}"
        );
        let exit = events
            .iter()
            .find(|event| event["event"] == "exit_check")
            .unwrap();
        assert!(exit["leftovers"].as_u64().unwrap() >= 1, "{events:?}");
    }
}

#[test]
fn a_tlc_child_that_times_out_leaves_nothing() {
    if support::skip_without(
        "TLC jar",
        pinned_jar().is_file(),
        "a_tlc_child_that_times_out_leaves_nothing",
    ) {
        return;
    }
    let temporary = TempDir::new("left-timeout");
    let log = temporary.0.join("engine.jsonl");
    let output = tlc_logged(&temporary.0, "hang", "2", &log, true);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(!text(&output).contains("leftover"), "{}", text(&output));
    let events = log_events(&log);
    assert!(
        events
            .iter()
            .any(|event| event["event"] == "child_end" && event["how"] == "timeout"),
        "{events:?}"
    );
    let exit = events
        .iter()
        .find(|event| event["event"] == "exit_check")
        .unwrap();
    assert_eq!(exit["leftovers"], 0, "{events:?}");
    let made = events
        .iter()
        .filter(|event| event["event"] == "temp_made")
        .count();
    let removed = events
        .iter()
        .filter(|event| event["event"] == "temp_removed" && event["ok"] == true)
        .count();
    assert!(made >= 1 && made == removed, "{events:?}");
}

#[cfg(target_os = "linux")]
#[test]
fn a_killed_talia_leaves_only_its_temporary_folder_on_linux() {
    if support::skip_without(
        "TLC jar",
        pinned_jar().is_file(),
        "a_killed_talia_leaves_only_its_temporary_folder_on_linux",
    ) {
        return;
    }
    let temporary = TempDir::new("left-kill");
    let java = fake_java(&temporary.0);
    let deep = model(&temporary.0, "deep.tal", DEEP);
    let tmp = temporary.0.join("tmp");
    fs::create_dir(&tmp).unwrap();
    let pid_file = temporary.0.join("java.pid");
    let mut talia = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TMPDIR", &tmp)
        .env("TALIA_JAVA", &java)
        .env("TALIA_TLC_JAR", pinned_jar())
        .env("FAKE_TLC", "hang")
        .env("FAKE_PID", &pid_file)
        .args([
            "check",
            "--engine",
            "tlc",
            "--json",
            "--no-assumption-check",
        ])
        .args(["--timeout", "120"])
        .arg(&deep)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    let started = Instant::now();
    while !pid_file.is_file() {
        assert!(
            started.elapsed() < Duration::from_secs(30),
            "the fake TLC did not start"
        );
        thread::sleep(Duration::from_millis(20));
    }
    let pid = fs::read_to_string(&pid_file).unwrap().trim().to_string();
    talia.kill().unwrap();
    talia.wait().unwrap();
    let killed = Instant::now();
    while running(&pid) {
        if killed.elapsed() > Duration::from_secs(5) {
            // SAFETY: this ends the leftover fake TLC process named by its pid file.
            unsafe { libc::kill(pid.parse().unwrap(), libc::SIGKILL) };
            panic!("the TLC child {pid} outlived a killed talia");
        }
        thread::sleep(Duration::from_millis(20));
    }
    let left: Vec<String> = fs::read_dir(&tmp)
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(left.len(), 1, "{left:?}");
    assert!(left[0].starts_with("talia-check-"), "{left:?}");
}

#[test]
fn parity_max_millis_bounds_both_legs() {
    let discovered = talia::trace::discover();
    if support::skip_without(
        "Java/TLC",
        discovered.is_ok(),
        "parity_max_millis_bounds_both_legs",
    ) {
        return;
    }
    let (_, jar) = discovered.unwrap();
    let directory = TempDir::new("parity-deadline");
    let started = Instant::now();
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("XDG_CACHE_HOME", &directory.0)
        .env("TALIA_TLC_JAR", jar)
        .args(["check", "examples/public/ports/TLC/model.tal"])
        .args(["--engine", "parity", "--json", "--workers", "2"])
        .args(["--memory-limit", "1024", "--timeout", "60"])
        .args(["--max-millis", "3000"])
        .output()
        .unwrap();
    let elapsed = started.elapsed();
    let all = text(&output);
    assert!(elapsed < Duration::from_secs(9), "{elapsed:?}: {all}");
    assert_eq!(output.status.code(), Some(1), "{all}");
    let report: Value = serde_json::from_slice(&output.stdout).expect("a JSON report");
    let jobs = report["jobs"].as_array().unwrap();
    let engine = |name: &str, actual: &str| {
        jobs.iter()
            .filter(|job| job["engine"] == name && job["actual"] == actual)
            .count()
    };
    assert!(engine("tlc", "Timeout") >= 1, "{all}");
    assert!(engine("native", "NotChecked") >= 1, "{all}");
    assert!(engine("native", "Holds") == 0, "{all}");
    let cut = jobs
        .iter()
        .find(|job| job["engine"] == "native" && job["actual"] == "NotChecked")
        .unwrap();
    assert_eq!(cut["incomplete"]["budget"], "max_millis", "{cut}");
    assert!(cut["matched"].is_null(), "{cut}");
}
