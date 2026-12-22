use super::super::super::ast::{DefBody, Kind};
use super::super::super::load::load;
use std::path::Path;

fn fixture(name: &str) -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/tla-input/propfair")
        .join(name)
}

#[test]
fn a_fairness_node_without_its_origin_is_refused() {
    let mut model = load(&fixture("Q.tla"), &fixture("QIn.cfg")).unwrap();
    assert!(super::super::emit(&model).is_ok());
    let def = model.defs.get_mut("Abs!AFair").expect("Abs!AFair");
    let DefBody::Expr(body) = &mut def.body else {
        panic!("Abs!AFair is an expression")
    };
    assert!(matches!(body.kind, Kind::Fair(..)));
    assert!(body.enabled_instance.is_some());
    body.enabled_instance = None;
    let refusal = match super::super::emit(&model) {
        Ok(_) => panic!("a WF/SF without its origin was admitted"),
        Err(refusal) => refusal,
    };
    assert_eq!(
        refusal.message,
        "fairness inside PROPERTY PIn: PIn (Q.tla:9:1) -> Abs!AFair (QAbs.tla:6:1): the abstract variable origin of Abs!Go is unavailable or outside the admitted instance path; ENABLED must bind abstract primes before substitution"
    );
}
