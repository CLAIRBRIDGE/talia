use super::*;

#[test]
fn split_model_tla_is_accepted_by_tlc_when_available() {
    let root = temporary("split-tlc");
    let entry = split_model(&root);
    let output = talia(&[
        "check",
        entry.to_str().unwrap(),
        "--engine",
        "tlc",
        "--timeout",
        "30",
    ]);
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    if crate::support::skip_when_denied(
        !output.status.success()
            && (text.contains("TLC jar not found")
                || text.contains("cannot run Java/TLC")
                || text.contains("TLC jar checksum mismatch")
                || text.contains("Listen failed on port")
                || text.contains("Operation not permitted")),
        "split_model_tla_is_accepted_by_tlc_when_available",
        "TLC unavailable in this environment",
    ) {
        fs::remove_dir_all(root).unwrap();
        return;
    }
    assert!(output.status.success(), "{text}");
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn split_model_checks_natively_and_compile_manifest_hashes_every_source() {
    let root = temporary("split");
    let entry = split_model(&root);
    let checked = talia(&["check", entry.to_str().unwrap(), "--engine", "native"]);
    assert!(
        checked.status.success(),
        "{}{}",
        String::from_utf8_lossy(&checked.stdout),
        String::from_utf8_lossy(&checked.stderr)
    );
    let checked_text = String::from_utf8_lossy(&checked.stdout);
    assert!(!checked_text.contains("state__count"), "{checked_text}");

    let out = root.join("build");
    let compiled = talia(&[
        "compile",
        entry.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    assert!(
        compiled.status.success(),
        "{}",
        String::from_utf8_lossy(&compiled.stderr)
    );
    let value: Value =
        serde_json::from_str(&fs::read_to_string(out.join("manifest.json")).unwrap()).unwrap();
    assert_eq!(value["talia_version"], env!("CARGO_PKG_VERSION"));
    let sources = value["sources"].as_array().unwrap();
    assert_eq!(sources.len(), 4);
    assert!(sources.iter().all(|source| {
        source["sha256"]
            .as_str()
            .is_some_and(|hash| hash.len() == 64)
    }));
    assert!(
        fs::read_to_string(out.join("Model.tla"))
            .unwrap()
            .contains("actions__inc__increment")
    );
    let tools = talia::trace::discover();
    if !crate::support::skip_without(
        "Java/TLC",
        tools.is_ok(),
        "split_model_checks_natively_and_compile_manifest_hashes_every_source",
    ) {
        let (java, jar) = tools.unwrap();
        let java_tmp = out.join("sany-tmp");
        fs::create_dir(&java_tmp).unwrap();
        let sany = Command::new(java)
            .arg(format!("-Djava.io.tmpdir={}", java_tmp.display()))
            .args(["-cp", jar.to_str().unwrap(), "tla2sany.SANY", "Model.tla"])
            .current_dir(&out)
            .output()
            .unwrap();
        assert!(
            sany.status.success(),
            "{}{}",
            String::from_utf8_lossy(&sany.stdout),
            String::from_utf8_lossy(&sany.stderr)
        );
    }

    let second = root.join("other.tal");
    fs::write(&second, "const x = 1\n").unwrap();
    let bundled = talia(&[
        "validate",
        entry.to_str().unwrap(),
        second.to_str().unwrap(),
    ]);
    assert!(!bundled.status.success());
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn hyphenated_import_emits_sany_valid_identifiers() {
    let root = temporary("hyphenated-sany");
    fs::write(
        root.join("talia.toml"),
        manifest("hyphenated", env!("CARGO_PKG_VERSION")),
    )
    .unwrap();
    fs::write(
        root.join("simple-read-first.tal"),
        "state count: Int\ninit { count = 0 }\naction increment { next { count' = count + 1 } }\n",
    )
    .unwrap();
    let entry = root.join("spec.tal");
    fs::write(
        &entry,
        "use simple-read-first as simple_read_first *\nstep { choose { increment } }\ninvariant nonnegative { count >= 0 }\nspec main {}\n",
    )
    .unwrap();
    let out = root.join("build");
    let compiled = talia(&[
        "compile",
        entry.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    assert!(
        compiled.status.success(),
        "{}",
        String::from_utf8_lossy(&compiled.stderr)
    );
    let source = fs::read_to_string(out.join("Model.tla")).unwrap();
    assert!(source.contains("simple_read_first__count"), "{source}");
    assert!(!source.contains("v_simple-read-first"), "{source}");

    let tools = talia::trace::discover();
    if !crate::support::skip_without(
        "Java/TLC",
        tools.is_ok(),
        "hyphenated_import_emits_sany_valid_identifiers",
    ) {
        let (java, jar) = tools.unwrap();
        let java_tmp = out.join("sany-tmp");
        fs::create_dir(&java_tmp).unwrap();
        let sany = Command::new(java)
            .arg(format!("-Djava.io.tmpdir={}", java_tmp.display()))
            .args(["-cp", jar.to_str().unwrap(), "tla2sany.SANY", "Model.tla"])
            .current_dir(&out)
            .output()
            .unwrap();
        assert!(
            sany.status.success(),
            "{}{}",
            String::from_utf8_lossy(&sany.stdout),
            String::from_utf8_lossy(&sany.stderr)
        );
    }
    fs::remove_dir_all(root).unwrap();
}
