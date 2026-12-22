use super::super::{lexer, parser::Parser};
use super::*;

fn parsed(name: &str, body: &str) -> Module {
    let file = format!("{name}.tla");
    let text = format!("---- MODULE {name} ----\n{body}\n====\n");
    let tokens = lexer::lex(&file, &text).unwrap();
    Parser::new(&file, tokens).module().unwrap()
}

fn saved(module: &Module) -> Option<String> {
    module.units.iter().find_map(|unit| match unit {
        Unit::Def(def) => match &def.body {
            DefBody::Expr(body) => body.local_instance.as_ref().map(ToString::to_string),
            _ => None,
        },
        _ => None,
    })
}

fn target(owner: &Module) -> Instance {
    owner
        .units
        .iter()
        .find_map(|unit| match unit {
            Unit::Instance(instance) if !instance.local => Some(instance.clone()),
            _ => None,
        })
        .unwrap()
}

#[test]
fn public_exports_follow_extends_without_exporting_private_names() {
    let mut sites = Sites::default();
    for module in [
        parsed(
            "Base",
            "CONSTANT c\nVARIABLE v\nPublic == v\nPublicFunction[i \\in {0}] == v\nLOCAL Private == v",
        ),
        parsed("Left", "EXTENDS Base\nLOCAL Hidden == v"),
        parsed("Right", "EXTENDS Base"),
        parsed("X", "EXTENDS Left, Right"),
    ] {
        capture(&module, &mut sites).unwrap();
    }
    assert!(sites.exports("X", "Public", &mut BTreeSet::new()).unwrap());
    assert!(
        sites
            .exports("X", "PublicFunction", &mut BTreeSet::new())
            .unwrap()
    );
    for name in ["c", "v", "Private", "Hidden", "Missing"] {
        assert!(!sites.exports("X", name, &mut BTreeSet::new()).unwrap());
    }
    assert!(
        !sites
            .exports("Sequences", "Len", &mut BTreeSet::new())
            .unwrap()
    );
}

#[test]
fn local_instance_declarations_do_not_refuse_omitted_parameters() {
    for declaration in ["CONSTANT a", "VARIABLE a"] {
        let mut sites = Sites::default();
        let owner = parsed("Mid", "LOCAL INSTANCE X WITH a <- b\nINSTANCE Lib");
        capture(&owner, &mut sites).unwrap();
        capture(&parsed("X", declaration), &mut sites).unwrap();
        let mut module = parsed("Lib", &format!("{declaration}\nInv == a = 0"));
        guard(&mut module, &target(&owner), &sites).unwrap();
        assert!(saved(&module).is_none());
    }
}

#[test]
fn public_instance_exports_follow_mixed_edges() {
    let mut sites = Sites::default();
    for module in [
        parsed("E", "a == 0"),
        parsed("Public", "INSTANCE E"),
        parsed("Extended", "EXTENDS Public"),
        parsed("X", "INSTANCE Extended"),
        parsed("Private", "LOCAL INSTANCE X"),
        parsed("Named", "I == INSTANCE X"),
        parsed("CycleA", "INSTANCE CycleB"),
        parsed("CycleB", "EXTENDS CycleA"),
    ] {
        capture(&module, &mut sites).unwrap();
    }
    assert!(sites.exports("X", "a", &mut BTreeSet::new()).unwrap());
    for module in ["Private", "Named"] {
        assert!(!sites.exports(module, "a", &mut BTreeSet::new()).unwrap());
    }
    assert!(!sites.exports("Named", "I", &mut BTreeSet::new()).unwrap());
    let reason = sites
        .exports("CycleA", "a", &mut BTreeSet::new())
        .unwrap_err();
    assert!(reason.contains("export cycle through CycleA"), "{reason}");
}

#[test]
fn site_snapshots_ignore_later_local_bindings() {
    for binding in ["LOCAL a == 0", "LOCAL INSTANCE X"] {
        let mut sites = Sites::default();
        let owner = parsed(
            "Mid",
            &format!("INSTANCE Lib\n{binding}\nI == INSTANCE Lib"),
        );
        capture(&owner, &mut sites).unwrap();
        capture(&parsed("X", "a == 0"), &mut sites).unwrap();
        let mut earlier = parsed("Lib", "CONSTANT a\nInv == a = 0");
        guard(&mut earlier, &target(&owner), &sites).unwrap();
        assert!(saved(&earlier).is_none());
        let Unit::Def(def) = owner.units.last().unwrap() else {
            panic!("definition")
        };
        let DefBody::Instance(instance) = &def.body else {
            panic!("instance")
        };
        let mut later = parsed("Lib", "CONSTANT a\nInv == a = 0");
        guard(&mut later, instance, &sites).unwrap();
        assert!(saved(&later).unwrap().contains("Mid.tla:4:1:"));
    }
}

#[test]
fn completed_summaries_do_not_depend_on_capture_order() {
    for reverse in [false, true] {
        let owner = parsed("Mid", "LOCAL INSTANCE X\nINSTANCE Lib");
        let mut modules = vec![
            owner.clone(),
            parsed("X", "INSTANCE E"),
            parsed("E", "a == 0"),
        ];
        if reverse {
            modules.reverse();
        }
        let mut sites = Sites::default();
        for module in modules {
            capture(&module, &mut sites).unwrap();
            if !sites.exports.contains_key("E") {
                assert!(sites.exports("X", "a", &mut BTreeSet::new()).is_err());
            }
        }
        let mut module = parsed("Lib", "CONSTANT a\nInv == a = 0");
        guard(&mut module, &target(&owner), &sites).unwrap();
        assert!(
            saved(&module)
                .unwrap()
                .contains("LOCAL INSTANCE X brings into Mid")
        );
    }
}

#[test]
fn unknown_exports_refuse_but_explicit_substitutions_bypass_uncertainty() {
    for dependency in [None, Some("EXTENDS Missing"), Some("INSTANCE Missing")] {
        let mut sites = Sites::default();
        let owner = parsed("Mid", "LOCAL INSTANCE X\nINSTANCE Lib");
        capture(&owner, &mut sites).unwrap();
        if let Some(dependency) = dependency {
            capture(&parsed("X", dependency), &mut sites).unwrap();
        }
        let mut module = parsed("Lib", "VARIABLE a\nInv == a = 0");
        guard(&mut module, &target(&owner), &sites).unwrap();
        let refusal = saved(&module).unwrap();
        assert!(refusal.contains("Mid.tla:3:1:"), "{refusal}");
        assert!(
            refusal
                .contains("cannot decide whether the LOCAL INSTANCE X exports the name a into Mid"),
            "{refusal}"
        );
        let missing = if dependency.is_some() { "Missing" } else { "X" };
        assert!(
            refusal.contains(&format!("module {missing} is not loaded")),
            "{refusal}"
        );

        let explicit = parsed("Explicit", "LOCAL INSTANCE X\nINSTANCE Lib WITH a <- b");
        capture(&explicit, &mut sites).unwrap();
        let mut module = parsed("Lib", "VARIABLE a\nInv == a = 0");
        guard(&mut module, &target(&explicit), &sites).unwrap();
        assert!(saved(&module).is_none());
    }
}

#[test]
fn local_instance_collision_does_not_choose_another_binding() {
    let mut sites = Sites::default();
    let owner = parsed(
        "Mid",
        "EXTENDS E\nLOCAL a == 2\nLOCAL INSTANCE X\nINSTANCE Lib",
    );
    capture(&owner, &mut sites).unwrap();
    for module in [parsed("E", "a == 0"), parsed("X", "a == 1")] {
        capture(&module, &mut sites).unwrap();
    }
    let mut module = parsed("Lib", "VARIABLE a\nInv == a = 0");
    guard(&mut module, &target(&owner), &sites).unwrap();
    let refusal = saved(&module).unwrap();
    assert!(
        refusal.contains("can mean the name a that the LOCAL INSTANCE X brings into Mid"),
        "{refusal}"
    );
    assert!(!refusal.contains("means the LOCAL definition"), "{refusal}");
    let Unit::Def(def) = module.units.last().unwrap() else {
        panic!("definition")
    };
    let DefBody::Expr(body) = &def.body else {
        panic!("expression")
    };
    assert!(
        matches!(&body.kind, Kind::Binary(_, value, _) if matches!(&value.kind, Kind::Name(name, _) if name == "a"))
    );
}
