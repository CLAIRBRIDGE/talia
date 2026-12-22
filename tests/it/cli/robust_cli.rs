#![cfg(unix)]

use crate::support;

use std::{
    fs,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::{Child, Command, Output, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::{Duration, Instant, SystemTime, UNIX_EPOCH},
};

static TEMP_ID: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(label: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let id = TEMP_ID.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "talia-robust-{label}-{}-{nanos}-{id}",
            std::process::id()
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn output_text(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

fn pinned_jar() -> PathBuf {
    std::env::var_os("TALIA_TLC_JAR")
        .filter(|path| !path.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join(".tools/tla2tools-1.7.4.jar"))
}

fn fixture() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/contracts/bool_reflexive.tal")
}

fn write_executable(path: &Path, source: &str) {
    fs::write(path, source).unwrap();
    let mut permissions = fs::metadata(path).unwrap().permissions();
    permissions.set_mode(0o755);
    fs::set_permissions(path, permissions).unwrap();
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
if [ -n "$FAKE_STARTED" ]; then
  printf '%s\n' "$$" > "$FAKE_STARTED"
fi
case "$FAKE_MODE" in
  crash)
    echo 'simulated TLC crash' >&2
    exit 73
    ;;
  wait)
    exec sleep 30
    ;;
  slow)
    sleep 1
    ;;
esac
printf '%s\n' '@!@!@STARTMSG 2193:0 @!@!@'
printf '%s\n' 'Model checking completed. No error has been found.'
printf '%s\n' '@!@!@ENDMSG 2193 @!@!@'
printf '%s\n' '@!@!@STARTMSG 2186:0 @!@!@'
printf '%s\n' 'Finished in 00s'
printf '%s\n' '@!@!@ENDMSG 2186 @!@!@'
"#,
    );
    path
}

fn fake_apalache(directory: &Path) -> PathBuf {
    let path = directory.join("fake-apalache");
    write_executable(
        &path,
        r#"#!/bin/sh
if [ -n "$FAKE_STARTED" ]; then
  printf '%s\n' "$$" > "$FAKE_STARTED"
fi
case "$FAKE_MODE" in
  wait) exec sleep 30 ;;
  crash) echo 'simulated Apalache crash' >&2; exit 73 ;;
esac
printf '%s\n' 'The outcome is: NoError'
printf '%s\n' 'Checker reports no error up to computation length'
"#,
    );
    path
}

fn tlc_check(root: &Path, java: &Path, mode: &str, timeout: u64) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TMPDIR", root)
        .env("TALIA_JAVA", java)
        .env("TALIA_TLC_JAR", pinned_jar())
        .env("FAKE_MODE", mode)
        .args(["check", "--engine", "tlc"])
        .arg(fixture())
        .args([
            "--json",
            "--no-assumption-check",
            "--timeout",
            &timeout.to_string(),
        ])
        .output()
        .unwrap()
}

fn assert_no_check_directories(root: &Path) {
    assert!(
        fs::read_dir(root).unwrap().all(|entry| !entry
            .unwrap()
            .file_name()
            .to_string_lossy()
            .starts_with("talia-check-")),
        "temporary check directory was not removed from {}",
        root.display()
    );
}

fn assert_failed_outcome(output: &Output, actual: &str, message: &str) {
    let text = output_text(output);
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(text.contains(&format!("\"actual\":\"{actual}\"")), "{text}");
    assert!(text.contains(message), "{text}");
    assert!(!text.contains("\"matched\":true"), "{text}");
}

#[test]
fn apalache_timeout_is_reported_and_cleans_up() {
    let temporary = TempDir::new("apalache-timeout");
    let apalache = fake_apalache(&temporary.0);
    let started = temporary.0.join("apalache-started");
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TMPDIR", &temporary.0)
        .env("TALIA_APALACHE", &apalache)
        .env("FAKE_MODE", "wait")
        .env("FAKE_STARTED", &started)
        .args(["check"])
        .arg(fixture())
        .args(["--engine", "apalache", "--json", "--timeout", "1"])
        .output()
        .unwrap();
    assert_failed_outcome(&output, "Timeout", "timed out and was terminated");
    assert_no_check_directories(&temporary.0);
    assert_process_stopped(&started);
}

fn wait_for_file(path: &Path) {
    let deadline = Instant::now() + Duration::from_secs(30);
    while !path.exists() && Instant::now() < deadline {
        thread::sleep(Duration::from_millis(10));
    }
    assert!(path.exists(), "timed out waiting for {}", path.display());
}

fn assert_process_stopped(pid_file: &Path) {
    wait_for_file(pid_file);
    let pid: libc::pid_t = fs::read_to_string(pid_file)
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(2);
    loop {
        // SAFETY: signal 0 only checks whether the recorded process still exists.
        if unsafe { libc::kill(pid, 0) } == -1 {
            break;
        }
        assert!(Instant::now() < deadline, "checker process {pid} survived");
        thread::sleep(Duration::from_millis(10));
    }
}

fn interrupt_check(temporary: &TempDir, engine: &str, executable: &Path) -> (Child, PathBuf) {
    let started = temporary.0.join(format!("{engine}-interrupt-started"));
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .env("TMPDIR", &temporary.0)
        .env("FAKE_MODE", "wait")
        .env("FAKE_STARTED", &started)
        .args(["check", "--engine", "tlc"])
        .arg(fixture())
        .args(["--engine", engine, "--json", "--timeout", "20"])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    if engine == "tlc" {
        command
            .env("TALIA_JAVA", executable)
            .env("TALIA_TLC_JAR", pinned_jar())
            .arg("--no-assumption-check");
    } else {
        command.env("TALIA_APALACHE", executable);
    }
    (command.spawn().unwrap(), started)
}

const CRLF_MODEL: &str = "state value: Int\r\n\r\ninit { value = 1 % 1 }\r\nstep { next {} }\r\n\r\ninvariant zero { value == 0 }\r\nspec main {}\r\n";

#[test]
fn compile_check_and_view_accept_arbitrary_crlf_source_names() {
    let temporary = TempDir::new("filenames");
    let filename = "- spaced ü'quote\"back\\slash*.tal";
    fs::write(temporary.0.join(filename), CRLF_MODEL).unwrap();

    let compiled = Command::new(env!("CARGO_BIN_EXE_talia"))
        .current_dir(&temporary.0)
        .args([
            "compile", "--out", "build", "--module", "Model_1", "--", filename,
        ])
        .output()
        .unwrap();
    assert!(compiled.status.success(), "{}", output_text(&compiled));
    let tla = fs::read_to_string(temporary.0.join("build/Model_1.tla")).unwrap();
    let diagnostic = talia::artifact::diagnostic_text(filename);
    let encoded = diagnostic.replace('\\', "\\\\").replace('"', "\\\"");
    assert!(
        tla.lines()
            .any(|line| line.starts_with("\\* ") && line.contains(&diagnostic))
    );
    assert!(tla.contains("Assert("));
    assert!(tla.contains(&encoded));
    assert!(!tla.contains('\r'));

    let checked = Command::new(env!("CARGO_BIN_EXE_talia"))
        .current_dir(&temporary.0)
        .args(["check", "--engine", "native", "--json", "--", filename])
        .output()
        .unwrap();
    let checked_text = output_text(&checked);
    assert!(checked.status.success(), "{checked_text}");
    assert!(
        checked_text.contains(&talia::artifact::quote(filename)),
        "{checked_text}"
    );

    let viewed = Command::new(env!("CARGO_BIN_EXE_talia"))
        .current_dir(&temporary.0)
        .args(["view", "--out", "diagram.html", "--", filename])
        .output()
        .unwrap();
    assert!(viewed.status.success(), "{}", output_text(&viewed));
    let html = fs::read_to_string(temporary.0.join("diagram.html")).unwrap();
    assert!(html.contains("&quot;back\\slash*"), "{html}");
}

#[test]
fn module_names_existing_outputs_and_lean_independence_are_enforced() {
    let source = fixture();
    for module in ["", "1Model", "Model-Name", "Mödel"] {
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args(["validate"])
            .arg(&source)
            .args(["--module", module])
            .output()
            .unwrap();
        let text = output_text(&output);
        assert_eq!(output.status.code(), Some(2), "{module:?}: {text}");
        assert!(
            text.contains("invalid generated module name"),
            "{module:?}: {text}"
        );
    }

    let temporary = TempDir::new("outputs");
    let existing = temporary.0.join("existing");
    fs::create_dir(&existing).unwrap();
    fs::write(existing.join("keep"), b"preserve me").unwrap();
    let refused = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["compile"])
        .arg(&source)
        .arg("--out")
        .arg(&existing)
        .output()
        .unwrap();
    assert_eq!(refused.status.code(), Some(2), "{}", output_text(&refused));
    assert_eq!(fs::read(existing.join("keep")).unwrap(), b"preserve me");

    let lean = temporary.0.join("fake-lean");
    let marker = temporary.0.join("lean-was-run");
    write_executable(&lean, "#!/bin/sh\n: > \"$LEAN_MARKER\"\nexit 99\n");
    let compiled = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TALIA_LEAN", &lean)
        .env("LEAN_MARKER", &marker)
        .args(["compile"])
        .arg(&source)
        .arg("--out")
        .arg(temporary.0.join("normal-build"))
        .output()
        .unwrap();
    assert!(compiled.status.success(), "{}", output_text(&compiled));
    assert!(!marker.exists(), "normal compile invoked Lean");
}

fn assert_interrupted_report(output: &Output, engine: &str) {
    let text = output_text(output);
    assert_eq!(output.status.code(), Some(130), "{engine}: {text}");
    assert!(
        text.contains("\"reason\":\"interrupted\""),
        "{engine}: {text}"
    );
    assert!(
        text.contains("\"actual\":\"ToolError\""),
        "{engine}: {text}"
    );
    assert!(!text.contains("\"matched\":true"), "{engine}: {text}");
}

#[test]
fn sigint_stops_native_exploration_with_a_nonmatching_partial_report() {
    let temporary = TempDir::new("native-interrupt");
    let model = temporary.0.join("unbounded.tal");
    fs::write(
        &model,
        "state n: Int\ninit { n = 0 }\naction up { next { n' = n + 1 } }\nstep { up }\ninvariant natural { n >= 0 }\nspec main {}\n",
    )
    .unwrap();
    let child = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", "--engine", "native", "--json", "--timeout", "60"])
        .args(["--memory-limit", "512"])
        .arg(&model)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    thread::sleep(Duration::from_millis(1500));
    // SAFETY: this sends SIGINT to the spawned talia process only.
    assert_eq!(
        unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGINT) },
        0
    );
    let output = child.wait_with_output().unwrap();
    assert_interrupted_report(&output, "native");
    assert!(
        output_text(&output).contains("native exploration interrupted by Ctrl-C"),
        "{}",
        output_text(&output)
    );
}

#[test]
fn sigint_during_refinement_fairness_reports_interruption() {
    let temporary = TempDir::new("refinement-fairness-interrupt");
    fs::write(
        temporary.0.join("abstract.tal"),
        include_str!("../../fixtures/refinement/interrupt_during_fairness/abstract.tal"),
    )
    .unwrap();
    let model = temporary.0.join("main.tal");
    fs::write(
        &model,
        include_str!("../../fixtures/refinement/interrupt_during_fairness/main.tal"),
    )
    .unwrap();
    let child = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "--engine",
            "native",
            "--json",
            "--timeout",
            "60",
            "--memory-limit",
            "2048",
            "--workers",
            "1",
        ])
        .arg(&model)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    thread::sleep(Duration::from_millis(1500));
    // SAFETY: SIGINT targets only the child started above.
    assert_eq!(
        unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGINT) },
        0
    );
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(130), "{}", output_text(&output));
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let fairness = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "target.fairness")
        .unwrap();
    assert_eq!(fairness["actual"], "ToolError");
    assert_eq!(fairness["reason"], "interrupted");
    assert_eq!(fairness["matched"], false);
    assert_eq!(fairness["states"], 100);
    assert!(!fairness["error"].as_str().unwrap().contains("timed out"));
    for job in report["jobs"].as_array().unwrap() {
        if job["property"] != "target.fairness" {
            assert_eq!(job["actual"], "Holds", "{job}");
        }
    }
}

#[test]
fn sigint_kills_z3_and_emits_a_nonmatching_partial_report() {
    let temporary = TempDir::new("z3-interrupt");
    let started = temporary.0.join("z3-started");
    let z3 = temporary.0.join("z3");
    write_executable(
        &z3,
        &format!(
            "#!/bin/sh\necho $$ > '{}'\nexec sleep 1000\n",
            started.display()
        ),
    );
    let child = Command::new(env!("CARGO_BIN_EXE_talia"))
        .env("TALIA_Z3", &z3)
        .args(["check", "--engine", "symbolic", "--json", "--timeout", "60"])
        .arg(fixture())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    wait_for_file(&started);
    thread::sleep(Duration::from_millis(200));
    // SAFETY: this sends SIGINT to the spawned talia process only.
    assert_eq!(
        unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGINT) },
        0
    );
    let output = child.wait_with_output().unwrap();
    assert_interrupted_report(&output, "symbolic");
    let text = output_text(&output);
    assert!(text.contains("Z3 check interrupted by Ctrl-C"), "{text}");
    assert!(text.contains("\"actual\":\"NotChecked\""), "{text}");
    assert_process_stopped(&started);
}

mod tool_tlc;
