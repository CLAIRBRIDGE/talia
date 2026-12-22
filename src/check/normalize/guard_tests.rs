use super::*;

#[test]
fn normalize_parameterized_guards_keep_helper_order_and_names() {
    let path = "tests/fixtures/repeated-work/parameterized-guard.tal";
    let source = include_str!("../../../tests/fixtures/repeated-work/parameterized-guard.tal");
    let compile = || {
        let checked = crate::check::check(crate::parser::parse(path, source).unwrap()).unwrap();
        crate::backend::compile(&checked, "Model")
            .unwrap()
            .artifacts
            .source
    };
    guards::LEGACY_PARAMETER_GUARDS.set(true);
    let before = compile();
    guards::LEGACY_PARAMETER_GUARDS.set(false);
    let after = compile();
    let names = |text: &str| {
        text.lines()
            .filter(|line| line.starts_with("TaliaEnabled_"))
            .map(str::to_owned)
            .collect::<Vec<_>>()
    };
    assert_eq!(names(&before), names(&after));
    let folder = std::env::temp_dir().join(format!("talia-rest-guard-{}", std::process::id()));
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join("before.tla"), before).unwrap();
    std::fs::write(folder.join("after.tla"), after).unwrap();
    std::fs::remove_dir_all(&folder).unwrap();
}
