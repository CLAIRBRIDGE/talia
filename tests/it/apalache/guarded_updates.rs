use talia::{backend, check, parser};

const MAP: &str = "\
state m[0..1]: Int
init { m = {0: 10, 1: 20} }
action put(k: Int) { next { m'[k] = m[1 - k] } }
step { choose k in 0..1 { put(k) } }
spec main {}
";

fn checked(source: &str) -> check::Checked {
    check::check(parser::parse("guarded-updates.tal", source).unwrap()).unwrap()
}

fn emit(source: &str) -> backend::Compilation {
    backend::compile_apalache(&checked(source), "Model", Some(2)).unwrap()
}

#[test]
fn checked_singleton_uses_except_without_removing_the_fallback() {
    let build = emit(MAP).artifacts;
    assert_eq!(build.source.matches(" EXCEPT ![").count(), 1);
    assert!(!build.source.contains("\\cup"));
    assert!(build.source.contains("THEN ((v_m' = v_m))"));
    let checks = build
        .runtime_checks
        .iter()
        .filter(|check| check.source.line == 3)
        .map(|check| check.message.split(": ").last().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(checks, ["map lookup key is absent"]);
}

#[test]
fn proved_observed_key_uses_except_and_a_partial_key_or_call_reconstructs() {
    let observed = emit(&format!("{MAP}\ninvariant probe {{ enabled put(1) }}"))
        .artifacts
        .source;
    assert!(
        !observed.contains("\\cup") && observed.contains(" EXCEPT !["),
        "{observed}"
    );
    for source in [
        MAP.replace("m'[k] = m[1 - k]", "m'[k // 0] = m[1 - k]"),
        MAP.replace("put(k) } }", "put(k // 0) } }"),
    ] {
        let text = emit(&source).artifacts.source;
        assert!(
            text.contains("\\cup") && !text.contains(" EXCEPT !["),
            "{text}"
        );
    }
}

#[test]
fn reconstructs_for_an_extensible_map_and_for_potentially_aliasing_writes() {
    let open = MAP
        .replace("state m[0..1]: Int", "state m: Map(Int, Int)")
        .replace("m = {0: 10, 1: 20}", "m = {:}")
        .replace("m'[k] = m[1 - k]", "m'[k] = 10");
    let aliases = MAP
        .replace("m'[k] = m[1 - k]", "m'[k] = 10\n  m'[1 - k] = 20")
        .replace("choose k in 0..1", "choose k in 0..2");
    for source in [&open, &aliases] {
        let text = emit(source).artifacts.source;
        assert!(
            text.contains("\\cup") && !text.contains(" EXCEPT !["),
            "{text}"
        );
    }
}

#[test]
fn inductive_apalache_does_not_use_the_ordinary_step_proof() {
    let checked = checked(MAP);
    let build = backend::compile_apalache_inductive(&checked, "Model")
        .unwrap()
        .artifacts;
    assert!(build.source.contains("\\cup") && !build.source.contains(" EXCEPT !["));
}
