use super::*;

#[test]
fn tlc_accepts_recursive_operator_parameters_and_bare_boolean_properties() {
    if support::skip_without(
        "Java/TLC",
        talia::trace::discover().is_ok(),
        "tlc_accepts_recursive_operator_parameters_and_bare_boolean_properties",
    ) {
        return;
    }
    for (entry, states) in [
        ("tests/tlc-regression/general/test43/model.tal", 1),
        ("tests/tlc-regression/test-model/Github715/model.tal", 2),
        ("tests/fixtures/integration/temporal_property_alias.tal", 1),
    ] {
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .args([
                "check",
                entry,
                "--engine",
                "tlc",
                "--json",
                "--timeout",
                "60",
                "--no-assumption-check",
            ])
            .output()
            .unwrap();
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        let report: serde_json::Value = serde_json::from_slice(&output.stdout).expect(&text);
        let jobs = report["jobs"].as_array().unwrap();
        assert!(!jobs.is_empty(), "{text}");
        assert!(jobs.iter().all(|job| job["actual"] == "Holds"), "{text}");
        assert!(jobs.iter().any(|job| job["states"] == states), "{text}");
    }
}

#[test]
fn narrowed_option_output_is_sany_valid_when_available() {
    let jar = std::env::var_os("TALIA_TLC_JAR")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(env!("CARGO_MANIFEST_DIR")).join(".tools/tla2tools-1.7.4.jar")
        });
    let java = talia::tooling::java_status();
    if support::skip_without(
        "Java/TLC",
        java.is_ok() && jar.is_file(),
        "narrowed_option_output_is_sany_valid_when_available",
    ) {
        return;
    }
    let checked = check::check(parse_file(
        "tests/fixtures/contracts/parameterized_options.tal",
    ))
    .unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let root = std::env::temp_dir().join(format!(
        "talia-option-narrowing-sany-{}-{nonce}",
        std::process::id()
    ));
    let java_tmp = root.join("java-tmp");
    fs::create_dir_all(&java_tmp).unwrap();
    fs::write(root.join("Model.tla"), compilation.artifacts.source).unwrap();
    let output = Command::new(java.unwrap().path)
        .arg(format!("-Djava.io.tmpdir={}", java_tmp.display()))
        .args(["-cp", jar.to_str().unwrap(), "tla2sany.SANY", "Model.tla"])
        .current_dir(&root)
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let _ = fs::remove_dir_all(root);
    assert!(output.status.success(), "{text}");
    assert!(
        text.contains("Semantic processing of module Model"),
        "{text}"
    );
}
