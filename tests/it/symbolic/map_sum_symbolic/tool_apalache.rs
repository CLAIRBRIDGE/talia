use super::*;

#[test]
fn apalache_sum_agrees_with_native_on_finite_variable_keys() {
    if available(true) {
        agreement(FINITE, true);
    }
}

#[test]
fn apalache_sum_agrees_with_native_on_string_state() {
    if available(true) {
        agreement(
            include_str!("../../../fixtures/parity/native-map-sum.tal"),
            true,
        );
    }
}

#[test]
fn apalache_sum_missing_keys_are_located_errors() {
    if available(true) {
        missing_keys(true);
    }
}

#[test]
fn apalache_sum_uses_typed_fold_and_runtime_guard() {
    let (checked, _) = compile(FINITE);
    let compiled = backend::compile_apalache(&checked, "Model", Some(2)).unwrap();
    let source = &compiled.artifacts.source;
    assert!(source.contains("ApaFoldSet(TaliaFoldOp_"), "{source}");
    assert!(source.contains("@type:"));
    assert!(source.contains("map lookup key is absent"));
    assert!(
        source
            .lines()
            .any(|line| line.starts_with("EXTENDS ") && line.contains("Apalache"))
    );
    assert!(!source.contains("FoldFunctionOnSet"));
    assert!(
        !compiled
            .artifacts
            .modules
            .iter()
            .any(|(name, _)| name == "Functions")
    );
}
