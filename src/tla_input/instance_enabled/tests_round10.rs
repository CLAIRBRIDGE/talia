use super::super::{instance, lexer, parser::Parser};
use super::*;

fn module(text: &str) -> Module {
    Parser::new("origins.tla", lexer::lex("origins.tla", text).unwrap())
        .module()
        .unwrap()
}

fn def<'a>(module: &'a Module, name: &str) -> &'a DefBody {
    &module
        .units
        .iter()
        .find_map(|unit| match unit {
            Unit::Def(def) if def.name == name => Some(def),
            _ => None,
        })
        .unwrap()
        .body
}

fn written(e: &Expr, variables: &[&str]) {
    assert!(matches!(e.kind, Kind::Enabled(_)));
    let origin = e.enabled_instance.as_ref().unwrap();
    assert_eq!(origin.module, "E");
    let names: Vec<_> = origin
        .variables
        .iter()
        .map(|(name, _)| name.as_str())
        .collect();
    assert_eq!(names.as_slice(), variables);
}

#[test]
fn inherited_enabled_source_forms_keep_written_frames() {
    let mut source = module(
        "---- MODULE E ----\nVARIABLE x\n\
         f[i \\in {ENABLED TRUE}] == ENABLED TRUE\n\
         ASSUME Named == ENABLED TRUE\nASSUME ENABLED TRUE\n\
         Good == LET I == INSTANCE L WITH p <- ENABLED TRUE IN I!Good\n\
         N == INSTANCE L WITH p <- ENABLED TRUE\n\
         O == INSTANCE Ops WITH Op <- LAMBDA v : ENABLED TRUE\n\
         INSTANCE L WITH p <- ENABLED TRUE\n====",
    );
    mark_module(&mut source).unwrap();
    let mut extending = module("---- MODULE Mid ----\nEXTENDS E\nVARIABLE a\n====");
    source.units.append(&mut extending.units);
    extending.units = source.units;
    mark_extended(&mut extending, &mut Variables::new()).unwrap();
    let DefBody::Function(binders, body) = def(&extending, "f") else {
        panic!()
    };
    written(body, &["x"]);
    let Kind::SetEnum(items) = &binders[0].domain.as_ref().unwrap().kind else {
        panic!()
    };
    written(&items[0], &["x"]);
    let assumes: Vec<_> = extending
        .units
        .iter()
        .filter_map(|unit| match unit {
            Unit::Assume(_, body) => Some(body),
            _ => None,
        })
        .collect();
    assert_eq!(assumes.len(), 2);
    for body in assumes {
        written(body, &["x"]);
    }
    let DefBody::Expr(body) = def(&extending, "Good") else {
        panic!()
    };
    let Kind::Let(defs, _) = &body.kind else {
        panic!()
    };
    let DefBody::Instance(inner) = &defs[0].body else {
        panic!()
    };
    written(&inner.with[0].1, &["x"]);
    let DefBody::Instance(named) = def(&extending, "N") else {
        panic!()
    };
    written(&named.with[0].1, &["x"]);
    let statement = extending
        .units
        .iter()
        .find_map(|unit| match unit {
            Unit::Instance(instance) => Some(instance),
            _ => None,
        })
        .unwrap();
    written(&statement.with[0].1, &["x"]);
    let target = module("---- MODULE L ----\nCONSTANT p\nGood == p\n====");
    let added = instance::instantiate(target, statement, Some("I"), Site::Named).unwrap();
    let substitution = added.defs.iter().find(|def| def.name == "I!p").unwrap();
    let DefBody::Expr(body) = &substitution.body else {
        panic!()
    };
    written(body, &["x"]);
    let DefBody::Instance(operator) = def(&extending, "O") else {
        panic!()
    };
    let target = module("---- MODULE Ops ----\nCONSTANT Op(_)\nGood == Op(0)\n====");
    let added = instance::instantiate(target, operator, Some("J"), Site::Named).unwrap();
    let substitution = added.defs.iter().find(|def| def.name == "J!Op").unwrap();
    let DefBody::Expr(body) = &substitution.body else {
        panic!()
    };
    written(body, &["x"]);
    extending.units.retain(|unit| {
        !matches!(unit, Unit::Instance(_))
            && !matches!(unit, Unit::Def(def) if matches!(def.body, DefBody::Instance(_)))
    });
    let site = super::super::ast::Instance {
        module: "Mid".into(),
        with: Vec::new(),
        at: extending.at.clone(),
        local: false,
    };
    let added = instance::instantiate(extending, &site, Some("M"), Site::Named).unwrap();
    let named = added.defs.iter().find(|def| def.name == "M!Named").unwrap();
    let DefBody::Expr(body) = &named.body else {
        panic!()
    };
    written(body, &["x"]);
    let function = added.defs.iter().find(|def| def.name == "M!f").unwrap();
    let DefBody::Function(binders, body) = &function.body else {
        panic!()
    };
    written(body, &["x"]);
    let Kind::SetEnum(items) = &binders[0].domain.as_ref().unwrap().kind else {
        panic!()
    };
    written(&items[0], &["x"]);
}

#[test]
fn local_substitution_copy_gets_written_frame() {
    let mut source = module(
        "---- MODULE E ----\nEXTENDS Base\nVARIABLE y\n\
         LOCAL INSTANCE L WITH p <- ENABLED TRUE\n====",
    );
    let Unit::Instance(site) = &source.units[1] else {
        panic!()
    };
    let target = module("---- MODULE L ----\nCONSTANT p\nGood == p\n====");
    let added = instance::instantiate(target, site, Some("E!L"), Site::Named).unwrap();
    source.units.pop();
    source.units.extend(added.defs.into_iter().map(Unit::Def));
    let mut known = Variables::from([("Base".into(), vec![("x".into(), "x".into())])]);
    mark_extended(&mut source, &mut known).unwrap();
    let DefBody::Expr(body) = def(&source, "E!L!p") else {
        panic!()
    };
    written(body, &["x", "y"]);
    let mut renamed = body.clone();
    instance::rename(
        &mut renamed,
        &HashMap::from([("x".into(), "other".into())]),
        &mut Vec::new(),
    );
    let origin = Origin {
        module: "E".into(),
        variables: known["E"].clone(),
        chain: Vec::new(),
    };
    mark(&mut renamed, &origin).unwrap();
    assert_eq!(
        renamed.enabled_instance.as_ref().unwrap().variables[0].1,
        "other"
    );
}

#[test]
fn loaded_lifted_with_retains_written_origin() {
    let folder = std::path::Path::new("tests/fixtures/tla-input");
    let model = super::super::load::load(
        &folder.join("Round10Let.tla"),
        &folder.join("Round10Let.cfg"),
    )
    .unwrap();
    let DefBody::Expr(body) = &model.defs["N!p"].body else {
        panic!()
    };
    let origin = body.enabled_instance.as_ref().unwrap();
    assert_eq!(origin.module, "Round10LetE");
    assert_eq!(origin.variables, vec![("x".into(), "x".into())]);
}

#[test]
fn expanded_enabled_keeps_written_frame() {
    let folder = std::path::Path::new("tests/fixtures/tla-input");
    let mut model = super::super::load::load(
        &folder.join("Round10With.tla"),
        &folder.join("Round10With.cfg"),
    )
    .unwrap();
    let mut template = model
        .defs
        .values()
        .find(
            |def| matches!(&def.body, DefBody::Expr(body) if matches!(body.kind, Kind::Enabled(_))),
        )
        .unwrap()
        .clone();
    template.name = "Wrap".into();
    template.params = vec![("Op".into(), 1)];
    let mut caller = template.clone();
    caller.name = "Expanded".into();
    caller.params.clear();
    caller.body = DefBody::Expr(Expr::new(
        Kind::Name(
            "Wrap".into(),
            vec![Expr::new(
                Kind::Name("Ignored".into(), Vec::new()),
                caller.at.clone(),
            )],
        ),
        caller.at.clone(),
    ));
    model.defs.insert(template.name.clone(), template);
    model.defs.insert(caller.name.clone(), caller);
    super::super::expand::expand_model(&mut model).unwrap();
    let DefBody::Expr(body) = &model.defs["Expanded"].body else {
        panic!()
    };
    assert!(matches!(body.kind, Kind::Enabled(_)));
    let origin = body.enabled_instance.as_ref().unwrap();
    assert_eq!(origin.module, "Round10WithE");
    assert_eq!(origin.variables, vec![("x".into(), "x".into())]);
}

#[test]
fn lifted_recursive_enabled_keeps_written_frame() {
    let mut source = module(
        "---- MODULE E ----\nVARIABLE x\n\
         Good == LET RECURSIVE F(_)\n\
         F(n) == IF n = 0 THEN ENABLED TRUE ELSE F(n - 1)\n\
         IN F(0)\n====",
    );
    mark_module(&mut source).unwrap();
    let Unit::Def(def) = &mut source.units[1] else {
        panic!()
    };
    let lifted = super::super::let_rec::lift(def).unwrap();
    assert_eq!(lifted.len(), 1);
    let DefBody::Expr(body) = &lifted[0].body else {
        panic!()
    };
    let Kind::If(_, enabled, _) = &body.kind else {
        panic!()
    };
    written(enabled, &["x"]);
}
