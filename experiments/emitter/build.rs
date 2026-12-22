use std::{env, fs, path::PathBuf};

fn main() {
    let output = PathBuf::from(env::var("OUT_DIR").unwrap());
    let input = "rules.isle";
    println!("cargo:rerun-if-changed={input}");
    let rust = cranelift_isle::compile::from_files(
        [input],
        &cranelift_isle::codegen::CodegenOptions {
            exclude_global_allow_pragmas: true,
            ..Default::default()
        },
    )
    .expect("compile typed translation rules");
    fs::write(output.join("rules.rs"), rust).unwrap();
}
