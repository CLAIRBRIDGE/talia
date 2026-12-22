use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

static NEXT: AtomicU64 = AtomicU64::new(0);

fn temporary(label: &str) -> PathBuf {
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let path = std::env::temp_dir().join(format!(
        "talia-{label}-{}-{nonce}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&path).unwrap();
    path
}

fn talia(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(args)
        .output()
        .unwrap()
}

fn manifest(name: &str, minimum: &str) -> String {
    format!("[project]\nname = \"{name}\"\nminimum-talia-version = \"{minimum}\"\n")
}

fn split_model(root: &Path) -> PathBuf {
    fs::create_dir(root.join("actions")).unwrap();
    fs::write(
        root.join("talia.toml"),
        manifest("split", env!("CARGO_PKG_VERSION")),
    )
    .unwrap();
    fs::write(
        root.join("state.tal"),
        "param n: Int\nstate count: 0..n\ninit { count = 0 }\n",
    )
    .unwrap();
    fs::write(
        root.join("actions/inc.tal"),
        "use state *\naction increment {\n  require count < n\n  next { count' = count + 1 }\n}\n\naction stay {\n  require count == n\n  next {}\n}\n",
    )
    .unwrap();
    fs::write(
        root.join("step.tal"),
        "use state *\nuse actions/inc *\nstep {\n  choose {\n    increment\n    stay\n  }\n}\n",
    )
    .unwrap();
    fs::write(root.join("ignored.tal"), "this is not valid Talia").unwrap();
    let entry = root.join("spec.tal");
    fs::write(
        &entry,
        "use state *\nuse step\ninvariant bounded { count >= 0 && count <= n }\nscenario small { state.n = 2 }\nspec main { expect Holds for bounded }\n",
    )
    .unwrap();
    entry
}

#[test]
fn init_writes_the_exact_manifest_and_refuses_overwrites() {
    let root = temporary("init");
    let output = talia(&["init", root.to_str().unwrap()]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let expected_name = root.file_name().unwrap().to_str().unwrap();
    assert_eq!(
        fs::read_to_string(root.join("talia.toml")).unwrap(),
        manifest(expected_name, env!("CARGO_PKG_VERSION"))
    );
    assert!(root.join("model.tal").is_file());
    assert!(root.join(".git").is_dir());
    assert!(root.join(".gitignore").is_file());
    let validated = talia(&["validate", root.join("model.tal").to_str().unwrap()]);
    assert!(
        validated.status.success(),
        "{}",
        String::from_utf8_lossy(&validated.stderr)
    );

    let refused = talia(&["init", root.to_str().unwrap()]);
    assert!(!refused.status.success());
    assert!(
        String::from_utf8_lossy(&refused.stderr).contains("refusing to overwrite existing file")
    );
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn manifest_unknown_keys_and_minimum_versions_are_errors() {
    let root = temporary("manifest");
    let entry = root.join("model.tal");
    fs::write(&entry, "state n: Int\ninit { n = 0 }\nstep { next {} }\n").unwrap();
    fs::write(
        root.join("talia.toml"),
        format!(
            "{}unknown = \"x\"\n",
            manifest("bad", env!("CARGO_PKG_VERSION"))
        ),
    )
    .unwrap();
    let unknown = talia(&["validate", entry.to_str().unwrap()]);
    let unknown = String::from_utf8_lossy(&unknown.stderr);
    assert!(
        unknown.contains("unknown manifest key unknown"),
        "{unknown}"
    );

    fs::write(root.join("talia.toml"), manifest("future", "9.0.0")).unwrap();
    let future = talia(&["validate", entry.to_str().unwrap()]);
    let future = String::from_utf8_lossy(&future.stderr);
    assert!(future.contains(env!("CARGO_PKG_VERSION")), "{future}");
    assert!(future.contains("9.0.0"), "{future}");
    fs::remove_dir_all(root).unwrap();
}

#[test]
fn root_relative_resolution_is_case_exact_and_missing_inferred_roots_suggest_init() {
    let root = temporary("paths");
    fs::create_dir(root.join("nested")).unwrap();
    fs::write(
        root.join("talia.toml"),
        manifest("paths", env!("CARGO_PKG_VERSION")),
    )
    .unwrap();
    fs::write(root.join("State.tal"), "state n: Int\ninit { n = 0 }\n").unwrap();
    let entry = root.join("nested/spec.tal");
    fs::write(&entry, "use state *\nstep { next {} }\n").unwrap();
    let wrong_case = talia(&["validate", entry.to_str().unwrap()]);
    let wrong_case = String::from_utf8_lossy(&wrong_case.stderr);
    assert!(
        wrong_case.contains("module state.tal was not found"),
        "{wrong_case}"
    );

    fs::remove_file(root.join("talia.toml")).unwrap();
    fs::write(&entry, "use missing\n").unwrap();
    let missing = talia(&["validate", entry.to_str().unwrap()]);
    let missing = String::from_utf8_lossy(&missing.stderr);
    assert!(missing.contains("talia init"), "{missing}");
    fs::remove_dir_all(root).unwrap();
}

mod tool_tlc;
