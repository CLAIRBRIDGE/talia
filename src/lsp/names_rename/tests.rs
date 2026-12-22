use super::project;
use crate::modules::{self, FileMapProvider};
use std::collections::BTreeMap;

#[test]
fn renames_declarations_uses_and_locals_without_comments_or_strings() {
    let source = "fn addFunction(firstValue: Int) -> Int {\n  let nextValue = firstValue + 1\n  nextValue\n}\n# addFunction\nconst label = \"addFunction\"\n";
    let provider =
        FileMapProvider::new(BTreeMap::from([("model.tal".into(), source.into())])).unwrap();
    let loaded = modules::load(&provider, "model.tal").unwrap();
    let renamed = &project(&loaded).unwrap()["model.tal"];
    assert!(renamed.contains("fn add_function(first_value: Int)"));
    assert!(renamed.contains("let next_value = first_value + 1"));
    assert!(renamed.contains("# addFunction"));
    assert!(renamed.contains("\"addFunction\""));
}

#[test]
fn renames_imported_declarations_and_qualified_uses_together() {
    let provider = FileMapProvider::new(BTreeMap::from([
            (
                "model.tal".into(),
                "use lib\nstate count: Int\ninit { count = lib.startValue }\nstep { next { count' = lib.addValue(count) } }\n".into(),
            ),
            (
                "lib.tal".into(),
                "pub const startValue = 0\npub fn addValue(currentValue: Int) -> Int { currentValue + 1 }\n".into(),
            ),
        ]))
        .unwrap();
    let loaded = modules::load(&provider, "model.tal").unwrap();
    let renamed = project(&loaded).unwrap();
    assert!(renamed["model.tal"].contains("lib.start_value"));
    assert!(renamed["model.tal"].contains("lib.add_value(count)"));
    assert!(renamed["lib.tal"].contains("const start_value"));
    assert!(renamed["lib.tal"].contains("fn add_value(current_value: Int)"));
}

#[test]
fn refuses_a_project_rename_that_collides() {
    let provider = FileMapProvider::new(BTreeMap::from([(
            "model.tal".into(),
            "const startValue = 0\nconst start_value = 1\nstate count: Int\ninit { count = startValue }\nstep { next {} }\n".into(),
        )]))
        .unwrap();
    let loaded = modules::load(&provider, "model.tal").unwrap();
    let error = project(&loaded).unwrap_err();
    assert!(error.contains("startValue"), "{error}");
    assert!(error.contains("start_value"), "{error}");
}

#[test]
fn floor_division_does_not_hide_rename_references() {
    let source = "const upperValue = 2\nconst answer = 8 // upperValue\n# upperValue\nconst label = \"upperValue // upperValue\"\nstate x: Int\ninit { x = answer }\nstep { next {} }\n";
    let provider =
        FileMapProvider::new(BTreeMap::from([("model.tal".into(), source.into())])).unwrap();
    let loaded = modules::load(&provider, "model.tal").unwrap();
    let renamed = &project(&loaded).unwrap()["model.tal"];
    assert!(renamed.contains("const upper_value = 2"));
    assert!(renamed.contains("8 // upper_value"));
    assert!(renamed.contains("# upperValue"));
    assert!(renamed.contains("\"upperValue // upperValue\""));
    let provider =
        FileMapProvider::new(BTreeMap::from([("model.tal".into(), renamed.clone())])).unwrap();
    let loaded = modules::load(&provider, "model.tal").unwrap();
    crate::check::check_with_names(loaded.declarations, loaded.names).unwrap();
}
