use super::*;

#[test]
fn scalar_model_certifies_and_check_certifies_before_running() {
    let lean = lean();
    if support::skip_without(
        "Lean",
        lean.is_some(),
        "scalar_model_certifies_and_check_certifies_before_running",
    ) {
        return;
    }
    let lean = lean.unwrap();
    let directory = TemporaryDirectory::create();
    let output = directory.0.join("build");
    let source = "experiments/emitter/fixtures/swap-preserve.tal";
    let compiled = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["compile", source, "--out"])
        .arg(&output)
        .arg("--certify-translation")
        .env("TALIA_LEAN", &lean)
        .output()
        .unwrap();
    assert!(
        compiled.status.success(),
        "{}",
        String::from_utf8_lossy(&compiled.stderr)
    );
    let manifest = fs::read_to_string(output.join("certificate/manifest.json")).unwrap();
    assert!(manifest.contains("talia-certificate-v1"));
    assert!(manifest.contains("source_hashes"));
    assert!(manifest.contains("proof_hashes"));
    assert!(manifest.contains("tla_printing"));
    assert!(manifest.contains("\"tlc\""));

    let checked = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            source,
            "--engine",
            "native",
            "--certify-translation",
        ])
        .env("TALIA_LEAN", lean)
        .output()
        .unwrap();
    assert!(
        checked.status.success(),
        "{}{}",
        String::from_utf8_lossy(&checked.stdout),
        String::from_utf8_lossy(&checked.stderr)
    );
    assert!(String::from_utf8_lossy(&checked.stderr).contains("before checking"));
}
