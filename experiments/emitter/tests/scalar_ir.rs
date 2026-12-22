use std::{fs, process::Command};
use talia_emitter_eval::{scalar_backend, scalar_isle};

const BINARY: &str = env!("CARGO_BIN_EXE_talia-emitter-eval");
const SOURCE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/fixtures/swap-preserve.tal");

#[test]
fn actual_ir_roundtrips_without_a_witness_translation() {
    let text = include_str!("../fixtures/swap-preserve.tal");
    let packet = scalar_backend::packet("swap.tal", text).unwrap();
    let input = packet.input.clone();
    assert_eq!(scalar_isle::lower(&input), packet.output);
    assert_eq!(input, packet.input);
    let json = packet.json();
    assert!(json.contains("\"after\":0"));
    assert!(json.contains("\"unchanged\":2"));
}

#[test]
fn integers_keep_precision_and_normalize_source_leading_zeroes() {
    let text = include_str!("../fixtures/large-integer.tal");
    let packet = scalar_backend::packet("large.tal", text).unwrap();
    let json = packet.json();
    assert!(json.contains("\"integer\":92233720368547758081234567890"));
    assert!(json.contains("\"integer\":3"));
}

#[test]
fn normal_compile_never_requires_lean_and_preserves_existing_outputs() {
    let directory = tempfile::tempdir().unwrap();
    let out = directory.path().join("build");
    let result = Command::new(BINARY)
        .args(["compile", "scalar", SOURCE])
        .arg(&out)
        .current_dir(directory.path())
        .env("TALIA_LEAN", "/no/lean/installed")
        .output()
        .unwrap();
    assert!(
        result.status.success(),
        "{}",
        String::from_utf8_lossy(&result.stderr)
    );
    assert!(!out.join("certificate").exists());
    let original = fs::read(out.join("Model.json")).unwrap();
    let second = Command::new(BINARY)
        .args(["compile", "scalar", SOURCE])
        .arg(&out)
        .output()
        .unwrap();
    assert_eq!(second.status.code(), Some(2));
    assert_eq!(fs::read(out.join("Model.json")).unwrap(), original);
}

#[test]
fn failed_certification_does_not_publish_output() {
    let directory = tempfile::tempdir().unwrap();
    let out = directory.path().join("build");
    let result = Command::new(BINARY)
        .args(["compile", "scalar", SOURCE])
        .arg(&out)
        .args(["--certify", "--lean", "/no/lean/installed"])
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(2));
    assert!(!out.exists());
    assert!(String::from_utf8_lossy(&result.stderr).contains("cannot run Lean"));
}

#[test]
fn unsupported_semantics_are_rejected_before_rendering() {
    for (name, text) in [
        ("computed", include_str!("../fixtures/computed-rhs.tal")),
        (
            "guarded",
            include_str!("../../../tests/compiler/fixtures/valid/guarded-choice.tal"),
        ),
    ] {
        assert!(scalar_backend::packet(name, text).is_err(), "{name}");
    }
}
