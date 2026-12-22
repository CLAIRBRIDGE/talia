use super::*;

#[test]
fn lean_certifies_the_flattened_two_instance_scalar_model_when_available() {
    let lean = std::env::var_os("TALIA_LEAN")
        .map(PathBuf::from)
        .filter(|path| path.is_file())
        .or_else(|| {
            let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join(".tools/lean-4.24.0-darwin_aarch64/bin/lean");
            path.is_file().then_some(path)
        });
    if support::skip_without(
        "Lean",
        lean.is_some(),
        "lean_certifies_the_flattened_two_instance_scalar_model_when_available",
    ) {
        return;
    }
    let root = std::env::temp_dir().join(format!(
        "talia-instance-lean-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let out = root.join("out");
    fs::create_dir(&root).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "compile",
            "tests/fixtures/instances/lean_instances.tal",
            "--out",
        ])
        .arg(&out)
        .arg("--certify-translation")
        .env("TALIA_LEAN", lean.unwrap())
        .output()
        .unwrap();
    let text = output_text(&output);
    assert!(output.status.success(), "{text}");
    assert!(text.contains("Lean-certified scalar Next"), "{text}");
    assert!(out.join("Model.tla").is_file());
    fs::remove_dir_all(root).unwrap();
}
