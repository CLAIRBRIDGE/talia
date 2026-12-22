use std::path::Path;

fn keys(spec: &str) -> usize {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/tla-input/modscope");
    let tla = dir.join(format!("{spec}.tla"));
    let cfg = dir.join(format!("{spec}.cfg"));
    let model = super::super::load::load(&tla, &cfg).unwrap_or_else(|e| panic!("{spec}: {e:?}"));
    model
        .defs
        .values()
        .map(|def| format!("{:?}", def.body).matches(super::MARK).count())
        .sum()
}

#[test]
fn table_keys_settle_where_no_other_meaning_exists() {
    assert_eq!(keys("ScopeC7c"), 0);
    assert!(keys("ScopeA2") > 0);
}
