use std::{fs, path::Path};
use talia::{backend, check, parser};

#[test]
fn selective_type_checks_and_filtered_pick_goldens() {
    for name in ["type-ok", "pick", "parameterized-guard"] {
        let fixture = format!("tests/fixtures/repeated-work/{name}.tal");
        let source = fs::read_to_string(&fixture).unwrap();
        let checked = check::check(parser::parse(&fixture, &source).unwrap()).unwrap();
        let compiled = backend::compile(&checked, "Model").unwrap();
        let golden = format!("tests/golden/fx-tla-{name}.tla");
        if std::env::var_os("TALIA_UPDATE_FX_TLA_GOLDENS").is_some() {
            fs::write(&golden, &compiled.artifacts.source).unwrap();
        }
        assert_eq!(
            compiled.artifacts.source,
            fs::read_to_string(Path::new(&golden)).unwrap(),
            "{name}"
        );
    }
}

#[test]
fn a_let_under_a_quantifier_is_evaluated_once() {
    let fixture = "tests/fixtures/repeated-work/quantifier-let.tal";
    let source = fs::read_to_string(fixture).unwrap();
    let checked = check::check(parser::parse(fixture, &source).unwrap()).unwrap();
    let compiled = backend::compile(&checked, "Model").unwrap();
    let text = &compiled.artifacts.source;
    let quantifier = text.find("\\E ").expect("a quantifier");
    let body = &text[quantifier..];
    assert!(body.contains("LET "), "{body}");
    let calls = body.matches("def_slow(").count();
    assert!(calls <= 2, "the force and the call only: {body}");
}
