use super::*;

#[test]
fn sany_parses_the_let_fixed_function_constructor_when_available() {
    let jar = std::env::var_os("TALIA_TLC_JAR")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(env!("CARGO_MANIFEST_DIR")).join(".tools/tla2tools-1.7.4.jar")
        });
    let java = talia::tooling::java_status();
    if support::skip_without(
        "Java/TLC",
        java.is_ok() && jar.is_file(),
        "sany_parses_the_let_fixed_function_constructor_when_available",
    ) {
        return;
    }

    let declarations = support::parse_file("tests/fixtures/contracts/let_fixed_primes.tal");
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let root = std::env::temp_dir().join(format!(
        "talia-let-fixed-sany-{}-{nonce}",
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
    let text = output_text(&output);
    let _ = fs::remove_dir_all(&root);
    assert!(output.status.success(), "{text}");
}

#[test]
fn native_and_tlc_agree_on_trailing_index_prime_when_available() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/contracts/prime_values.tal",
            "--engine",
            "parity",
            "--json",
            "--timeout",
            "60",
        ])
        .output()
        .unwrap();
    let text = output_text(&output);
    let unavailable = text.contains("cannot run Java/TLC")
        || text.contains("Java not found")
        || text.contains("TLC jar not found")
        || text.contains("TLC jar checksum mismatch")
        || text.contains("Operation not permitted");
    if support::skip_without(
        "Java/TLC",
        output.status.success() || !unavailable,
        "native_and_tlc_agree_on_trailing_index_prime_when_available",
    ) {
        return;
    }
    assert!(output.status.success(), "{text}");
    assert!(text.contains("\"engines_disagree_count\":0"), "{text}");
    let holds = text.matches("\"actual\":\"Holds\"").count();
    assert!(holds >= 2, "{text}");
    assert_eq!(text.matches("\"actual\":").count(), holds, "{text}");
    assert!(text.contains("\"kind\":\"non_canonical_prime\""), "{text}");
}

#[test]
fn explicit_current_and_next_indexes_check_on_tlc_when_available() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/contracts/prime_state_indexes.tal",
            "--engine",
            "tlc",
            "--json",
            "--timeout",
            "60",
        ])
        .output()
        .unwrap();
    let text = output_text(&output);
    let unavailable = text.contains("cannot run Java/TLC")
        || text.contains("Java not found")
        || text.contains("TLC jar not found")
        || text.contains("TLC jar checksum mismatch")
        || text.contains("Operation not permitted");
    if support::skip_without(
        "Java/TLC",
        output.status.success() || !unavailable,
        "explicit_current_and_next_indexes_check_on_tlc_when_available",
    ) {
        return;
    }
    assert!(output.status.success(), "{text}");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let jobs = report["jobs"].as_array().unwrap();
    for (property, actual) in [
        ("next_index", "Holds"),
        ("different_indexes", "Counterexample"),
    ] {
        assert_eq!(
            jobs.iter().find(|job| job["property"] == property).unwrap()["actual"],
            actual,
            "{text}"
        );
    }
}

#[test]
fn native_and_tlc_agree_that_let_values_stay_fixed_when_available() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/contracts/let_fixed_primes.tal",
            "--engine",
            "parity",
            "--json",
            "--timeout",
            "60",
        ])
        .output()
        .unwrap();
    let text = output_text(&output);
    let unavailable = text.contains("cannot run Java/TLC")
        || text.contains("Java not found")
        || text.contains("TLC jar not found")
        || text.contains("TLC jar checksum mismatch")
        || text.contains("Operation not permitted");
    if support::skip_without(
        "Java/TLC",
        output.status.success() || !unavailable,
        "native_and_tlc_agree_that_let_values_stay_fixed_when_available",
    ) {
        return;
    }
    assert!(output.status.success(), "{text}");
    assert!(text.contains("\"engines_disagree_count\":0"), "{text}");
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let jobs = report["jobs"].as_array().unwrap();
    for (property, actual) in [
        ("fixed_call", "Holds"),
        ("fixed_index", "Holds"),
        ("reevaluated_index", "Counterexample"),
        ("explicit_next_let", "Holds"),
    ] {
        assert_eq!(
            jobs.iter().find(|job| job["property"] == property).unwrap()["actual"],
            actual,
            "{text}"
        );
    }
}
