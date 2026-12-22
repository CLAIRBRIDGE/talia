use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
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
        let path =
            std::env::temp_dir().join(format!("talia-{label}-{}-{nanos}-{id}", std::process::id()));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn pinned_jar() -> PathBuf {
    std::env::var_os("TALIA_TLC_JAR")
        .filter(|path| !path.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join(".tools/tla2tools-1.7.4.jar"))
}

fn cache_jar(root: &Path) -> PathBuf {
    root.join("talia/tla2tools-1.7.4.jar")
}

fn cache_env(command: &mut Command, root: &Path) {
    #[cfg(windows)]
    command.env("LOCALAPPDATA", root);
    #[cfg(not(windows))]
    command.env("XDG_CACHE_HOME", root);
}

#[cfg(all(unix, not(debug_assertions)))]
#[test]
fn optimized_setup_ignores_the_hidden_local_test_url() {
    use std::os::unix::fs::PermissionsExt;

    let cache = TempDir::new("setup-release-url");
    let curl = cache.0.join("curl");
    let requested_url = cache.0.join("requested-url");
    fs::write(
        &curl,
        r#"#!/bin/sh
[ "$#" -eq 7 ] && [ "$5" = "--output" ] || exit 46
printf '%s\n' "$7" > "$TALIA_TEST_CURL_URL_LOG"
printf 'partial download fixture\n' > "$6"
exit 47
"#,
    )
    .unwrap();
    fs::set_permissions(&curl, fs::Permissions::from_mode(0o700)).unwrap();

    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    cache_env(&mut command, &cache.0);
    let output = command
        .env("PATH", &cache.0)
        .env("TALIA_TEST_CURL_URL_LOG", &requested_url)
        .env("TALIA_TEST_TLC_URL", "file:///hidden-test-override.jar")
        .arg("setup")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{stderr}");
    assert!(
        stderr.contains("download failed with exit status: 47"),
        "{stderr}"
    );
    assert_eq!(
        fs::read_to_string(requested_url).unwrap().trim_end(),
        talia::tooling::TLC_URL
    );
    let installed = cache_jar(&cache.0);
    assert!(!installed.exists(), "failed download was installed");
    assert!(
        fs::read_dir(installed.parent().unwrap())
            .unwrap()
            .next()
            .is_none(),
        "failed download left a cached temporary file"
    );
}

#[test]
fn setup_rejects_an_unpinned_local_jar_as_setup_error() {
    let cache = TempDir::new("setup-invalid");
    let input = cache.0.join("wrong.jar");
    fs::write(&input, b"not TLC").unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    cache_env(&mut command, &cache.0);
    let output = command
        .args(["setup", "--jar"])
        .arg(&input)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(error.contains("checksum mismatch"), "{error}");
    assert!(error.contains("talia setup --jar <path>"), "{error}");
}

#[test]
fn explicit_missing_jar_wins_over_the_cached_copy() {
    let temporary = TempDir::new("missing-jar");
    let missing = temporary.0.join("missing.jar");
    let cached = cache_jar(&temporary.0);
    fs::create_dir_all(cached.parent().unwrap()).unwrap();
    fs::write(cached, b"fixture").unwrap();
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    cache_env(&mut command, &temporary.0);
    let output = command
        .arg("doctor")
        .env("TALIA_TLC_JAR", missing)
        .output()
        .unwrap();
    let report = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(0), "{report}");
    assert!(
        report.contains("TLC: unavailable (optional; needed only for --engine tlc or parity): TLC jar not found at "),
        "{report}"
    );
    assert!(report.contains("talia setup --jar <path>"), "{report}");
}

#[test]
fn doctor_without_any_tool_reports_every_line_and_exits_zero() {
    let temporary = TempDir::new("doctor-no-tools");
    let missing = |name: &str| temporary.0.join(name);
    let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
    command
        .arg("doctor")
        .current_dir(&temporary.0)
        .env("TALIA_JAVA", missing("java"))
        .env("TALIA_TLC_JAR", missing("tla2tools.jar"))
        .env("TALIA_APALACHE", missing("apalache-mc"))
        .env("TALIA_Z3", missing("z3"))
        .env("TALIA_LEAN", missing("lean"))
        .env("TALIA_REF_BIN", missing("talia-ref"));
    let output = command.output().unwrap();
    let report = String::from_utf8_lossy(&output.stdout);
    assert_eq!(output.status.code(), Some(0), "{report}");
    let lines = report.lines().collect::<Vec<_>>();
    assert_eq!(lines.len(), 8, "{report}");
    for (line, prefix) in lines.iter().zip([
        "Talia: ",
        "Java: unavailable (optional; needed only for --engine tlc or parity): ",
        "TLC: unavailable (optional; needed only for --engine tlc or parity): ",
        "Apalache: unavailable (optional; needed only for --engine apalache or parity-symbolic): ",
        "Z3: 5.1.0",
        "Z3 selected: unavailable (Z3 binary not found at ",
        "Lean: not configured (optional; ",
        "Lean checker: unavailable (optional; needed only for talia check --certify): ",
    ]) {
        assert!(line.starts_with(prefix), "{line}\n{report}");
    }
    assert!(lines[4].ends_with(" (linked)"), "{report}");
    assert_eq!(fs::read_dir(&temporary.0).unwrap().count(), 0, "{report}");
}

#[test]
fn setup_does_not_offer_a_z3_download() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["setup", "--z3"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&output.stderr).contains("unexpected argument '--z3'"));
}

mod tool_apalache {
    use super::*;

    #[test]
    fn doctor_reports_apalache_without_writing_to_the_working_directory() {
        let found = talia::trace::discover_apalache();
        if crate::support::skip_without(
            "Apalache",
            found.is_ok(),
            "doctor_reports_apalache_without_writing_to_the_working_directory",
        ) {
            return;
        }
        let apalache = found.unwrap();
        let directory = TempDir::new("doctor-apalache");
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .arg("doctor")
            .current_dir(&directory.0)
            .env("TALIA_APALACHE", &apalache)
            .env_remove("TMPDIR")
            .output()
            .unwrap();
        let report = String::from_utf8_lossy(&output.stdout);
        assert_eq!(output.status.code(), Some(0), "{report}");
        let resolved = fs::canonicalize(&apalache).unwrap();
        assert!(
            report.contains(&format!(
                "Apalache: {} (version 0.62.3)",
                resolved.display()
            )),
            "{report}"
        );
        assert_eq!(fs::read_dir(&directory.0).unwrap().count(), 0, "{report}");
    }
}

mod tool_tlc {
    use super::*;

    #[test]
    fn setup_installs_a_verified_local_jar() {
        let source = pinned_jar();
        if crate::support::skip_without(
            "pinned TLC jar",
            source.exists(),
            "setup_installs_a_verified_local_jar",
        ) {
            return;
        }
        let cache = TempDir::new("setup-local");
        let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
        cache_env(&mut command, &cache.0);
        let output = command
            .args(["setup", "--jar"])
            .arg(&source)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let installed = cache_jar(&cache.0);
        assert_eq!(fs::read(&installed).unwrap(), fs::read(source).unwrap());
        assert!(String::from_utf8_lossy(&output.stdout).contains("Installed verified TLC:"));
        assert!(
            fs::read_dir(installed.parent().unwrap())
                .unwrap()
                .all(|entry| !entry
                    .unwrap()
                    .file_name()
                    .to_string_lossy()
                    .ends_with(".tmp"))
        );
    }

    #[cfg(all(not(windows), debug_assertions))]
    #[test]
    fn setup_download_path_uses_the_hidden_local_test_url() {
        let source = pinned_jar();
        if crate::support::skip_without(
            "pinned TLC jar",
            source.exists(),
            "setup_download_path_uses_the_hidden_local_test_url",
        ) {
            return;
        }
        let cache = TempDir::new("setup-curl");
        let mut command = Command::new(env!("CARGO_BIN_EXE_talia"));
        cache_env(&mut command, &cache.0);
        let output = command
            .env("TALIA_TEST_TLC_URL", format!("file://{}", source.display()))
            .arg("setup")
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(
            fs::read(cache_jar(&cache.0)).unwrap(),
            fs::read(source).unwrap()
        );
    }

    #[test]
    fn doctor_reports_java_jar_and_optional_lean_status() {
        let source = pinned_jar();
        if crate::support::skip_without(
            "pinned TLC jar",
            source.exists(),
            "doctor_reports_java_jar_and_optional_lean_status",
        ) {
            return;
        }
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .arg("doctor")
            .env("TALIA_TLC_JAR", &source)
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let report = String::from_utf8_lossy(&output.stdout);
        assert!(report.contains("Talia: "), "{report}");
        assert!(report.contains("Java: "), "{report}");
        assert!(report.contains("Java 11+: yes"), "{report}");
        assert!(report.contains("SHA-256 936a2620"), "{report}");
        assert!(report.contains("verified"), "{report}");
        assert!(report.contains("\nApalache: "), "{report}");
        assert!(report.contains("\nZ3: "), "{report}");
        assert!(report.contains("Lean: "), "{report}");
    }
}
