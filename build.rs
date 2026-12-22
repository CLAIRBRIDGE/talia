use std::{env, fs, path::PathBuf};
fn main() {
    if env::var_os("CARGO_FEATURE_NATIVE").is_some()
        && env::var("CARGO_CFG_TARGET_ARCH").as_deref() != Ok("wasm32")
    {
        let source = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("vendor/z3");
        let manifest = source.join("CMakeLists.txt");
        println!("cargo:rerun-if-changed={}", manifest.display());
        assert!(
            manifest.is_file(),
            "The pinned Z3 source is missing; run `git submodule update --init` from the repository root."
        );
        for (part, expected) in [("MAJOR", "5"), ("MINOR", "1"), ("PATCH", "0")] {
            assert_eq!(
                env::var(format!("DEP_Z3_VERSION_{part}")).as_deref(),
                Ok(expected),
                "Build from the Talia repository root to use its pinned Z3 5.1.0 source."
            );
        }
    }
    if env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("wasm32") {
        println!("cargo:rustc-link-arg=-z");
        println!("cargo:rustc-link-arg=stack-size=67108864");
    }
    let output = PathBuf::from(env::var("OUT_DIR").unwrap());
    for (input, target, label) in [
        (
            "src/backend/rules.isle",
            "backend_rules.rs",
            "structural backend rules",
        ),
        (
            "src/certification/scalar.isle",
            "certification_scalar.rs",
            "certification scalar rules",
        ),
    ] {
        println!("cargo:rerun-if-changed={input}");
        let code = cranelift_isle::compile::from_files(
            [input],
            &cranelift_isle::codegen::CodegenOptions {
                exclude_global_allow_pragmas: true,
                ..Default::default()
            },
        )
        .unwrap_or_else(|error| panic!("{label}: {error}"));
        fs::write(output.join(target), code).unwrap();
    }
    let proofs = PathBuf::from(env::var("CARGO_MANIFEST_DIR").unwrap()).join("proofs/translation");
    for name in [
        "ScalarNext.lean",
        "ScalarCertificate.lean",
        "CheckScalar.lean",
    ] {
        let source = proofs.join(name);
        println!("cargo:rerun-if-changed={}", source.display());
        fs::copy(source, output.join(name)).unwrap();
    }
}
