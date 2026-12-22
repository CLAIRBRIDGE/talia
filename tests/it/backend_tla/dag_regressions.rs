use std::collections::BTreeMap;
use talia::{ast::DeclKind, check, modules, parser};

#[test]
fn dag_helper_diamond_preserves_the_first_enabled_witness() {
    let mut source = String::from("state flag: Bool\ninit { flag = False }\n");
    for i in 0..40 {
        let body = if i < 38 {
            format!("f_{}() && f_{}()", i + 1, i + 2)
        } else {
            "flag".into()
        };
        source.push_str(&format!("fn f_{i}() -> Bool {{ {body} }}\n"));
    }
    source.push_str("action tick { require f_0()\nnext { flag' = !flag } }\nstep { tick }\n");
    let checked = check::check(parser::parse("diamond.tal", &source).unwrap()).unwrap();
    assert!(checked.declarations.iter().any(|d| d.name == "f_0"));

    let source = "state flag: Bool\ninit { flag = False }\nderived first = enabled b\nderived second = enabled b\naction a { require first && second\nnext {} }\naction b { require enabled a\nnext {} }\nstep { a }\n";
    let error = check::check(parser::parse("cycle.tal", source).unwrap())
        .err()
        .unwrap();
    assert_eq!(
        error.message,
        "enabled forms a cycle: a requires first, which tests enabled b, and b requires enabled a"
    );
}

#[test]
fn dag_constants_share_values_across_fairness_scenarios() {
    let mut source = String::from("param seed: Int\nconst c_0 = seed\n");
    for i in 1..=40 {
        source.push_str(&format!("const c_{i} = c_{} + c_{}\n", i - 1, i - 1));
    }
    source.push_str("state tick: Bool\ninit { tick = False }\naction serve(id: Int) { next { tick' = !tick } }\nstep { choose id in {c_40} { serve(id) } }\nspec main { fair serve(c_40) }\nscenario one { seed = 1 }\nscenario two { seed = 2 }\n");
    let checked = check::check(parser::parse("constants.tal", &source).unwrap()).unwrap();
    assert_eq!(
        checked
            .declarations
            .iter()
            .filter(|d| matches!(d.kind, DeclKind::Scenario { .. }))
            .count(),
        2
    );
}

#[test]
fn dag_constant_sets_are_shared_during_symmetry_validation() {
    let mut source = String::from("type Node { A\nB }\nconst nodes_0 = {A, B}\n");
    for i in 1..=40 {
        source.push_str(&format!(
            "const nodes_{i} = set.union(nodes_{}, nodes_{})\n",
            i - 1,
            i - 1
        ));
    }
    source.push_str("state tick: Bool\ninit { tick = False }\nstep { next { tick' = !tick } }\nspec main { symmetric nodes_40 }\n");
    let checked = check::check(parser::parse("symmetry-dag.tal", &source).unwrap()).unwrap();
    assert_eq!(checked.symmetries[0].group_size, 2);
}

#[test]
fn dag_nested_templates_preserve_instance_names_and_spans() {
    let mut files = BTreeMap::new();
    for i in 0..40 {
        let nested = if i < 39 {
            format!("use m_{} as child\ninst inner = child()\n", i + 1)
        } else {
            String::new()
        };
        files.insert(
            format!("m_{i}.tal"),
            format!("{nested}state flag: Bool\ninit {{ flag = False }}\n"),
        );
    }
    let provider = modules::FileMapProvider::new(files).unwrap();
    let project = modules::load(&provider, "m_0.tal").unwrap();
    let states = project
        .declarations
        .iter()
        .filter(|d| matches!(d.kind, DeclKind::State { .. }))
        .collect::<Vec<_>>();
    assert_eq!(states.len(), 40);
    assert!(
        states
            .iter()
            .any(|d| d.name == format!("{}flag", "inner__".repeat(39)))
    );
    let deepest = states
        .iter()
        .find(|d| d.name == format!("{}flag", "inner__".repeat(39)))
        .unwrap();
    let mut entry = "m_0.tal".to_string();
    for i in 1..40 {
        entry = format!("m_{i}.tal[{entry}::inner]");
    }
    assert_eq!(deepest.span.file, entry);
}

#[test]
fn dag_import_edges_read_each_request_once_after_authorization() {
    use std::cell::{Cell, RefCell};
    use talia::modules::{ProvidedSource, SourceProvider};
    struct Counting {
        provider: modules::FileMapProvider,
        reads: RefCell<BTreeMap<String, usize>>,
        authorizations: Cell<usize>,
        deny_second: Cell<bool>,
    }
    impl SourceProvider for Counting {
        fn read(&self, path: &str) -> Result<Option<ProvidedSource>, String> {
            *self.reads.borrow_mut().entry(path.into()).or_default() += 1;
            self.provider.read(path)
        }
        fn is_dependency(&self, name: &str) -> bool {
            name == "dep"
        }
        fn validate_dependency_import(&self, _: &str, _: Option<&str>) -> Result<(), String> {
            self.authorizations.set(self.authorizations.get() + 1);
            if self.deny_second.get() && self.authorizations.get() == 2 {
                Err("denied dependency edge".into())
            } else {
                Ok(())
            }
        }
        fn root_description(&self) -> String {
            ".".into()
        }
    }
    let mut files = BTreeMap::from([("dep/leaf.tal".into(), "pub const value = 1\n".into())]);
    let mut root = String::new();
    for i in 0..40 {
        files.insert(format!("m_{i}.tal"), "use dep/leaf\n".into());
        root.push_str(&format!("use m_{i}\n"));
    }
    root.push_str("const answer = 42\n");
    files.insert("main.tal".into(), root);
    let provider = Counting {
        provider: modules::FileMapProvider::new(files).unwrap(),
        reads: RefCell::default(),
        authorizations: Cell::new(0),
        deny_second: Cell::new(false),
    };
    let project = modules::load(&provider, "main.tal").unwrap();
    assert_eq!(project.sources.len(), 42);
    assert!(provider.reads.borrow().values().all(|count| *count == 1));
    assert_eq!(provider.authorizations.get(), 40);
    provider.authorizations.set(0);
    provider.deny_second.set(true);
    let error = modules::load(&provider, "main.tal").unwrap_err();
    assert_eq!(error.message, "denied dependency edge");
    assert_eq!(error.span.file, "m_1.tal");
}
