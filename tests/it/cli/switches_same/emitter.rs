use super::*;

#[test]
fn an_emitter_switch_changes_no_warning() {
    let (wrong, acting) = emitter_differences(EMITTER_MODELS);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    let idle = EMITTER
        .iter()
        .filter(|switch| !acting.contains(*switch))
        .collect::<Vec<_>>();
    assert!(
        idle.is_empty(),
        "no model of the list changes the text: {idle:?}"
    );
}
