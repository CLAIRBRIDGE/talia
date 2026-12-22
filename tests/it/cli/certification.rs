use crate::support;

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

static TEMP_ID: AtomicU64 = AtomicU64::new(0);

struct TemporaryDirectory(PathBuf);

impl TemporaryDirectory {
    fn create() -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let id = TEMP_ID.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "talia-certification-test-{}-{nanos}-{id}",
            std::process::id()
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
}

impl Drop for TemporaryDirectory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn lean() -> Option<PathBuf> {
    std::env::var_os("TALIA_LEAN")
        .map(PathBuf::from)
        .filter(|path| path.is_file())
        .or_else(|| {
            let path = Path::new(env!("CARGO_MANIFEST_DIR"))
                .join(".tools/lean-4.24.0-darwin_aarch64/bin/lean");
            path.is_file().then_some(path)
        })
}

#[test]
fn unsupported_models_list_all_out_of_scope_constructs_before_lean() {
    for (fixture, expected) in [
        (
            "tests/fixtures/contracts/records.tal",
            &["record declaration `Reply`", "record value"][..],
        ),
        (
            "tests/fixtures/contracts/fragment_updates.tal",
            &[
                "update-fragment declaration `set_pair`",
                "update-fragment application `set_pair`",
            ],
        ),
        (
            "tests/fixtures/contracts/fairness_scope.tal",
            &["weak fairness conjunct"],
        ),
        (
            "tests/fixtures/contracts/set_library.tal",
            &["set-library call `set.union`"],
        ),
        (
            "tests/fixtures/derived.tal",
            &["derived declaration `doubled`"],
        ),
    ] {
        let directory = TemporaryDirectory::create();
        let output = directory.0.join("build");
        let result = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args(["compile", fixture, "--out"])
            .arg(&output)
            .arg("--certify-translation")
            .env("TALIA_LEAN", "/definitely/missing/lean")
            .output()
            .unwrap();
        let error = String::from_utf8_lossy(&result.stderr);
        assert_eq!(result.status.code(), Some(2), "{fixture}: {error}");
        assert!(!output.exists(), "{fixture} published output");
        assert!(
            error.contains("unsupported construct"),
            "{fixture}: {error}"
        );
        assert!(error.contains(&format!("{fixture}:")), "{fixture}: {error}");
        for construct in expected {
            assert!(
                error.contains(construct),
                "{fixture}: missing {construct}\n{error}"
            );
        }
    }
}

#[test]
fn missing_lean_does_not_publish_main_cli_output() {
    let directory = TemporaryDirectory::create();
    let output = directory.0.join("build");
    let result = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "compile",
            "experiments/emitter/fixtures/swap-preserve.tal",
            "--out",
        ])
        .arg(&output)
        .arg("--certify-translation")
        .env("TALIA_LEAN", "/definitely/missing/lean")
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(2));
    assert!(!output.exists());
    assert!(String::from_utf8_lossy(&result.stderr).contains("cannot run Lean"));
}

#[test]
fn recursive_function_uses_the_certification_coverage_error_path() {
    let result = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/contracts/recursion_sum.tal",
            "--engine",
            "native",
            "--certify-translation",
        ])
        .env("TALIA_LEAN", "/definitely/missing/lean")
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&result.stderr);
    assert!(stderr.contains("certification requires the scalar-update subset"));
    assert!(stderr.contains("helper function declaration `sum`"));
    assert!(!stderr.contains("cannot run Lean"));
}

#[test]
fn generic_function_uses_the_existing_certification_coverage_error_path() {
    let result = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/compiler/fixtures/valid/generic-apalache.tal",
            "--engine",
            "native",
            "--certify-translation",
        ])
        .env("TALIA_LEAN", "/definitely/missing/lean")
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&result.stderr);
    assert!(stderr.contains("certification requires the scalar-update subset"));
    assert!(stderr.contains("helper function declaration `range`"));
    assert!(!stderr.contains("cannot run Lean"));
}

#[test]
fn parameterized_messages_use_the_existing_certification_message_path() {
    let result = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/contracts/parameterized_options.tal",
            "--engine",
            "native",
            "--certify-translation",
        ])
        .env("TALIA_LEAN", "/definitely/missing/lean")
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&result.stderr);
    assert!(stderr.contains("certification requires the scalar-update subset"));
    assert!(
        stderr.contains("non-scalar state type `Option("),
        "{stderr}"
    );
    assert!(!stderr.contains("__T"), "{stderr}");
    assert!(!stderr.contains("cannot run Lean"));
}

#[test]
fn higher_order_function_uses_the_existing_certification_coverage_error_path() {
    let result = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/compiler/fixtures/valid/higher-order-apalache.tal",
            "--engine",
            "native",
            "--certify-translation",
        ])
        .env("TALIA_LEAN", "/definitely/missing/lean")
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&result.stderr);
    assert!(stderr.contains("certification requires the scalar-update subset"));
    assert!(stderr.contains("helper function declaration `apply`"));
    assert!(!stderr.contains("cannot run Lean"));
}

mod tool_lean;
