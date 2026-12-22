use super::*;

fn lake() -> Option<PathBuf> {
    std::env::var_os("TALIA_LEAN")
        .map(PathBuf::from)
        .and_then(|lean| lean.parent().map(|folder| folder.join("lake")))
        .filter(|path| path.is_file())
        .or_else(|| {
            std::env::split_paths(&std::env::var_os("PATH")?)
                .map(|folder| folder.join("lake"))
                .find(|path| path.is_file())
        })
}

#[test]
fn the_search_and_view_proofs_compile_with_the_standard_axioms() {
    let test = "the_search_and_view_proofs_compile_with_the_standard_axioms";
    let lake = lake();
    if support::skip_without("Lean", lake.is_some(), test) {
        return;
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let ran = run(
        Command::new("python3")
            .arg("-I")
            .arg(root.join("scripts/lean/check_lean_search.py"))
            .arg("--lake")
            .arg(lake.unwrap())
            .current_dir(root),
        Duration::from_secs(1800),
    );
    talia::test_tools::ran("Lean");
    let text = format!("{}{}", ran.stdout, ran.stderr);
    assert!(
        !ran.timed_out,
        "check_lean_search.py: the time limit\n{text}"
    );
    assert!(ran.success, "check_lean_search.py failed\n{text}");
    for wanted in [
        "check_lean_search: PASS",
        "lake build of 17 modules with their imports: PASS",
        "in 14 modules: checked",
        "9 variants; rejections by kind: {'proof failure': 9}",
    ] {
        assert!(text.contains(wanted), "no line {wanted:?}\n{text}");
    }
    eprintln!("{text}");
}
