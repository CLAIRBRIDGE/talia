use super::*;

fn sleeping_z3(directory: &Path) -> PathBuf {
    let path = directory.join("sleeping-z3");
    write_executable(
        &path,
        r#"#!/bin/sh
while IFS= read -r line; do
  case "$line" in
    "(check-sat)") echo $$ > "$FAKE_PID.new"; mv "$FAKE_PID.new" "$FAKE_PID"; exec sleep 60 ;;
    "(exit)") exit 0 ;;
  esac
done
"#,
    );
    path
}

fn start(temporary: &TempDir, log: &Path) -> (std::process::Child, u32) {
    let z3 = sleeping_z3(&temporary.0);
    let deep = model(&temporary.0, "deep.tal", DEEP);
    let pid_file = temporary.0.join("z3.pid");
    let talia = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TALIA_Z3", &z3)
        .env("FAKE_PID", &pid_file)
        .env("TALIA_REQUIRE_CLEAN_EXIT", "1")
        .args([
            "check",
            "--engine",
            "symbolic",
            "--json",
            "--timeout",
            "120",
        ])
        .arg("--engine-log")
        .arg(log)
        .arg(&deep)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let started = Instant::now();
    while !pid_file.is_file() {
        assert!(
            started.elapsed() < Duration::from_secs(30),
            "the fake Z3 did not start"
        );
        thread::sleep(Duration::from_millis(20));
    }
    let pid = fs::read_to_string(&pid_file)
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    (talia, pid)
}

fn running(pid: u32) -> bool {
    #[cfg(target_os = "linux")]
    {
        fs::read_to_string(format!("/proc/{pid}/stat")).is_ok_and(|stat| {
            !stat
                .rsplit(')')
                .next()
                .is_some_and(|rest| rest.trim_start().starts_with('Z'))
        })
    }
    #[cfg(not(target_os = "linux"))]
    {
        // SAFETY: signal 0 only tests that the process exists.
        unsafe { libc::kill(pid as libc::pid_t, 0) == 0 }
    }
}

fn events(log: &Path) -> Vec<Value> {
    fs::read_to_string(log)
        .unwrap()
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect()
}

#[test]
fn a_stopped_talia_ends_its_z3_child_and_nothing_is_left() {
    let temporary = TempDir::new("left-z3-term");
    let log = temporary.0.join("engine.jsonl");
    let (talia, pid) = start(&temporary, &log);
    // SAFETY: this signals the talia process that this test started.
    unsafe { libc::kill(talia.id() as libc::pid_t, libc::SIGTERM) };
    let output = talia.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(130), "{}", text(&output));
    assert!(!running(pid), "the Z3 child {pid} outlived a stopped talia");
    assert!(!text(&output).contains("leftover"), "{}", text(&output));
    let events = events(&log);
    let child = |kind: &str| {
        events
            .iter()
            .any(|event| event["event"] == kind && event["tool"] == "Z3" && event["pid"] == pid)
    };
    assert!(child("child_start") && child("child_end"), "{events:?}");
    let exit = events
        .iter()
        .find(|event| event["event"] == "exit_check")
        .unwrap();
    assert_eq!(exit["leftovers"], 0, "{events:?}");
}

#[cfg(target_os = "linux")]
fn assert_ends(pid: u32, child: &str) {
    let killed = Instant::now();
    while running(pid) {
        if killed.elapsed() > Duration::from_secs(5) {
            // SAFETY: this ends the fake tool that this test started, named by its pid file.
            unsafe { libc::kill(pid as libc::pid_t, libc::SIGKILL) };
            panic!("the {child} child {pid} outlived a killed talia");
        }
        thread::sleep(Duration::from_millis(20));
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_killed_talia_ends_its_z3_child_on_linux() {
    let temporary = TempDir::new("left-z3-kill");
    let log = temporary.0.join("engine.jsonl");
    let (mut talia, pid) = start(&temporary, &log);
    talia.kill().unwrap();
    talia.wait().unwrap();
    assert_ends(pid, "Z3");
    let events = events(&log);
    assert!(
        events.iter().all(|event| event["event"] != "exit_check"),
        "a killed talia ran its check at exit: {events:?}"
    );
}

#[cfg(target_os = "linux")]
fn sleeping_lean(directory: &Path) -> PathBuf {
    let path = directory.join("sleeping-lean");
    write_executable(
        &path,
        r#"#!/bin/sh
if [ "$1" = "--version" ]; then
  echo 'Lean (version 4.24.0, x86_64-unknown-linux-gnu, Release)'
  exit 0
fi
echo $$ > "$FAKE_PID.new"; mv "$FAKE_PID.new" "$FAKE_PID"; exec sleep 60
"#,
    );
    path
}

#[cfg(target_os = "linux")]
#[test]
fn a_killed_talia_ends_its_lean_child_on_linux() {
    let temporary = TempDir::new("left-lean-kill");
    let pid_file = temporary.0.join("lean.pid");
    let mut talia = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TMPDIR", &temporary.0)
        .env("TALIA_LEAN", sleeping_lean(&temporary.0))
        .env("FAKE_PID", &pid_file)
        .args(["check", "--engine", "native", "--certify-translation"])
        .arg(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/experiments/emitter/fixtures/swap-preserve.tal"
        ))
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    let started = Instant::now();
    while !pid_file.is_file() {
        assert!(
            started.elapsed() < Duration::from_secs(30),
            "the fake Lean did not start"
        );
        thread::sleep(Duration::from_millis(20));
    }
    let pid = fs::read_to_string(&pid_file)
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    talia.kill().unwrap();
    talia.wait().unwrap();
    assert_ends(pid, "Lean");
}

const ONE_EVALUATION: &str = "fn grow(xs: List(Int), n: Int) -> List(Int)\n  decreases n\n{\n  if n <= 0 { xs } else { grow(list.concat(xs, xs), n - 1) }\n}\nstate x: Int\ninit { x = 0 }\nstep { next {} }\ninvariant wide { grow([x], 24).size > 0 }\nspec main {}\n";

#[test]
fn the_last_resort_memory_stop_closes_the_engine_log() {
    let temporary = TempDir::new("last-resort");
    let log = temporary.0.join("engine.jsonl");
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("XDG_CACHE_HOME", &temporary.0)
        .env("TALIA_REQUIRE_CLEAN_EXIT", "1")
        .args(["check", "--engine", "native", "--json", "--workers", "1"])
        .args(["--memory-limit", "64", "--timeout", "120"])
        .arg("--engine-log")
        .arg(&log)
        .arg(model(&temporary.0, "wide.tal", ONE_EVALUATION))
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    assert!(
        stderr.starts_with("error: the run stopped at its memory limit: resident memory "),
        "{stderr}"
    );
    assert!(
        stderr.contains("did not stop before the hard limit of 128 MB"),
        "{stderr}"
    );
    let report: serde_json::Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", text(&output)));
    let jobs = report["jobs"].as_array().unwrap();
    assert_eq!(jobs.len(), 2, "{report}");
    for job in jobs {
        assert_eq!(job["actual"], "ToolError", "{job}");
        assert_eq!(job["reason"], "memory limit", "{job}");
        assert!(stderr.contains(job["error"].as_str().unwrap()), "{job}");
    }
    assert!(!stderr.contains("leftover"), "{stderr}");
    let events = events(&log);
    let end = events.last().unwrap();
    assert_eq!(end["event"], "end", "{events:?}");
    assert_eq!(end["events"], events.len() as u64 - 2, "{events:?}");
    let exit = events
        .iter()
        .find(|event| event["event"] == "exit_check")
        .unwrap();
    assert_eq!(exit["last_resort"], true, "{events:?}");
    assert_eq!(exit["leftovers"], 0, "{events:?}");
}

#[test]
fn the_last_resort_memory_stop_writes_the_profile() {
    let temporary = TempDir::new("last-resort-profile");
    let profile = temporary.0.join("profile.json");
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("XDG_CACHE_HOME", &temporary.0)
        .args(["check", "--engine", "native", "--json", "--workers", "1"])
        .args(["--memory-limit", "64", "--timeout", "120"])
        .arg("--profile")
        .arg(&profile)
        .arg(model(&temporary.0, "wide.tal", ONE_EVALUATION))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(1), "{}", text(&output));
    let written =
        fs::read_to_string(&profile).unwrap_or_else(|error| panic!("{error}: {}", text(&output)));
    let profile: Value = serde_json::from_str(&written).unwrap();
    assert_eq!(profile["schema"], "talia-profile-v1", "{profile}");
    assert_eq!(profile["stopped"], "last-resort memory exit", "{profile}");
    let open = profile["open_phases"].as_array().unwrap();
    assert!(
        open.iter()
            .any(|phase| phase["phase"] == "engine" && phase["open_ns"].as_u64() > Some(0)),
        "{profile}"
    );
}

mod tool_apalache {
    use super::*;

    #[test]
    fn an_apalache_run_leaves_nothing_in_the_temporary_folder() {
        if support::skip_without(
            "Apalache",
            talia::trace::discover_apalache().is_ok(),
            "an_apalache_run_leaves_nothing_in_the_temporary_folder",
        ) {
            return;
        }
        let temporary = TempDir::new("left-apalache");
        let tmp = temporary.0.join("tmp");
        fs::create_dir(&tmp).unwrap();
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .env("TMPDIR", &tmp)
            .env("TALIA_REQUIRE_CLEAN_EXIT", "1")
            .args(["check", "--engine", "apalache", "--json", "--length", "8"])
            .args(["--memory-limit", "2048", "--timeout", "300"])
            .arg(model(&temporary.0, "deep.tal", DEEP))
            .output()
            .unwrap();
        assert!(
            jobs(&output)
                .iter()
                .any(|(name, actual, _)| name == "below_six" && actual == "Counterexample"),
            "{}",
            text(&output)
        );
        let left: Vec<String> = fs::read_dir(&tmp)
            .unwrap()
            .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
            .collect();
        assert!(left.is_empty(), "{left:?}: {}", text(&output));
    }
}
