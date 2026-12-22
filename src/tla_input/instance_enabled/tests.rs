use super::super::{lexer, parser::Parser};
use super::*;

fn module(text: &str) -> Module {
    Parser::new("frames.tla", lexer::lex("frames.tla", text).unwrap())
        .module()
        .unwrap()
}

fn enabled(module: &Module) -> Vec<Expr> {
    let mut found = Vec::new();
    for unit in &module.units {
        let (domains, body) = match unit {
            Unit::Def(def) => match &def.body {
                DefBody::Expr(body) => (Vec::new(), body),
                DefBody::Function(binders, body) => (
                    binders.iter().filter_map(|b| b.domain.as_ref()).collect(),
                    body,
                ),
                _ => continue,
            },
            Unit::Assume(_, body) => (Vec::new(), body),
            _ => continue,
        };
        for e in domains.into_iter().chain(std::iter::once(body)) {
            super::super::expand::visit(&mut e.clone(), &mut Vec::new(), &mut |e, _| {
                if matches!(e.kind, Kind::Enabled(_)) {
                    found.push(e.clone());
                }
                Ok(false)
            })
            .unwrap();
        }
    }
    found
}

#[test]
fn enabled_instance_keeps_only_its_written_module() {
    let mut inner = module("---- MODULE Inner ----\nVARIABLE x\nInv == ENABLED TRUE\n====");
    mark_module(&mut inner).unwrap();
    inner.name = "Middle".into();
    inner
        .units
        .insert(0, Unit::Variables(vec![("a".into(), inner.at.clone())]));
    mark_module(&mut inner).unwrap();
    let mut node = enabled(&inner).remove(0);
    let origin = node.enabled_instance.as_ref().unwrap();
    assert_eq!(origin.module, "Inner");
    assert_eq!(
        origin.variables,
        vec![(String::from("x"), String::from("x"))]
    );
    super::super::instance::rename(
        &mut node,
        &HashMap::from([("x".into(), "renamed".into())]),
        &mut Vec::new(),
    );
    let origin = node.enabled_instance.as_ref().unwrap();
    assert_eq!(origin.module, "Inner");
    assert_eq!(
        origin.variables,
        vec![(String::from("x"), String::from("renamed"))]
    );
}

#[test]
fn enabled_function_and_named_assume_are_marked() {
    let mut source = module(
        "---- MODULE Forms ----\nVARIABLE a\nf[i \\in {ENABLED TRUE}] == ENABLED TRUE\nASSUME Named == ENABLED TRUE\n====",
    );
    mark_module(&mut source).unwrap();
    let nodes = enabled(&source);
    assert_eq!(nodes.len(), 4);
    for e in nodes {
        let origin = e.enabled_instance.unwrap();
        assert_eq!(origin.module, "Forms");
        assert_eq!(origin.variables[0].0, "a");
    }
}

#[test]
fn inherited_enabled_origin_excludes_extending_variables() {
    let mut inherited = module("---- MODULE E ----\nVARIABLE x\nGood == ENABLED TRUE\n====");
    mark_module(&mut inherited).unwrap();
    let mut extending = module("---- MODULE Mid ----\nVARIABLE a\nOwn == ENABLED TRUE\n====");
    inherited.units.append(&mut extending.units);
    extending.units = inherited.units;
    mark_module(&mut extending).unwrap();
    let nodes = enabled(&extending);
    let inherited = nodes[0].enabled_instance.as_ref().unwrap();
    assert_eq!(inherited.module, "E");
    assert_eq!(inherited.variables, vec![("x".into(), "x".into())]);
    let own = nodes[1].enabled_instance.as_ref().unwrap();
    assert_eq!(own.module, "Mid");
    assert_eq!(
        own.variables,
        vec![("x".into(), "x".into()), ("a".into(), "a".into())]
    );
}

#[test]
fn shared_extends_variables_survive_unit_deduplication() {
    let mut known = Variables::new();
    let mut base = module("---- MODULE E ----\nVARIABLE x\n====");
    mark_extended(&mut base, &mut known).unwrap();
    let mut branch =
        module("---- MODULE Branch ----\nEXTENDS E\nVARIABLE y\nGood == ENABLED TRUE\n====");
    mark_extended(&mut branch, &mut known).unwrap();
    let mut node = enabled(&branch).remove(0);
    let origin = node.enabled_instance.as_ref().unwrap();
    assert_eq!(origin.module, "Branch");
    assert_eq!(
        origin.variables,
        vec![("x".into(), "x".into()), ("y".into(), "y".into())]
    );
    super::super::instance::rename(
        &mut node,
        &HashMap::from([("x".into(), "renamed".into())]),
        &mut Vec::new(),
    );
    assert_eq!(node.enabled_instance.unwrap().variables[0].1, "renamed");
}
