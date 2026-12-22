use super::*;

#[test]
fn cost_names_keep_collisions_aliases_and_sorted_reverse_matches() {
    let mut names = NameTable::default();
    for i in 0..20_000 {
        names.insert(format!("g_{i:05}"), format!("n_{i}"), format!("m.n_{i}"));
    }
    for i in 0..20_000 {
        assert_eq!(names.display(&format!("g_{i:05}")), format!("n_{i}"));
        assert_eq!(
            names.generated_for_qualified(&format!("m.n_{i}")),
            Some(&format!("g_{i:05}"))
        );
    }
    names.insert("z".into(), "n_0".into(), "m.n_0".into());
    assert_eq!(names.display("g_00000"), "m.n_0");
    assert_eq!(names.generated_for_qualified("m.n_0").unwrap(), "g_00000");
    names.insert_generated_alias("alias".into(), "n_0".into());
    assert_eq!(names.display("g_00000"), "n_0");
    names.remove_name("g_00000");
    assert_eq!(names.generated_for_qualified("m.n_0").unwrap(), "z");
}

#[test]
fn cost_local_scopes_restore_only_new_names() {
    let mut locals = LocalNames::default();
    locals.insert("outer".into());
    let mut checkpoints = Vec::new();
    for i in 0..20_000 {
        checkpoints.push(locals.checkpoint());
        locals.insert(format!("local_{i}"));
        locals.insert("outer".into());
    }
    for (i, checkpoint) in checkpoints.into_iter().enumerate().rev() {
        assert!(locals.contains(&format!("local_{i}")));
        locals.restore(checkpoint);
        assert!(!locals.contains(&format!("local_{i}")));
        assert!(locals.contains("outer"));
    }
}

#[test]
fn cost_type_dependency_chain_keeps_parameter_order() {
    let mut text = String::from("param Second: Type\nparam First: Type\n");
    for i in 0..2_000 {
        let field = if i == 1_999 {
            "(First, Second)".into()
        } else {
            format!("Type{}", i + 1)
        };
        text.push_str(&format!(
            "type Type{i} {{ Constructor{i}(value: {field}) }}\n"
        ));
    }
    let parsed = parser::parse_module("types.tal", &text).unwrap();
    let module = ModuleData {
        type_dependencies: Default::default(),
        key: "types.tal".into(),
        source: ProvidedSource {
            name: "types.tal".into(),
            canonical: "types.tal".into(),
            text,
            watch_path: None,
            builtin: false,
            package: None,
        },
        parsed,
        imports: vec![],
    };
    let dependencies = instance_types::module_type_dependencies(&module);
    assert_eq!(dependencies.len(), 2_000);
    assert!(
        dependencies
            .values()
            .all(|parameters| parameters == &["Second", "First"])
    );
}

#[test]
#[ignore = "writes the mapped corpus manifest on a benchmark machine"]
fn mapped_cost_corpus_manifest() {
    fn visit(path: &std::path::Path, output: &mut Vec<String>) {
        let mut entries = std::fs::read_dir(path)
            .unwrap()
            .map(|entry| entry.unwrap().path())
            .collect::<Vec<_>>();
        entries.sort();
        for path in entries {
            if path.is_dir() {
                visit(&path, output);
            } else if path.extension().is_some_and(|ext| ext == "tal") {
                let Ok(provider) = DiskProvider::new(&path) else {
                    continue;
                };
                let Ok(project) = load(&provider, provider.entry()) else {
                    continue;
                };
                if project.names.mapped_instances().next().is_some() {
                    output.push(path.to_string_lossy().into_owned());
                }
            }
        }
    }
    let mut paths = Vec::new();
    for root in ["examples", "tests/fixtures", "tests/compiler/fixtures"] {
        visit(std::path::Path::new(root), &mut paths);
    }
    let out = std::env::var_os("TALIA_MAPPED_INPUTS_OUT").map_or_else(
        || std::env::temp_dir().join("talia-mapped-inputs.json"),
        std::path::PathBuf::from,
    );
    std::fs::write(out, serde_json::to_string_pretty(&paths).unwrap()).unwrap();
    println!("mapped corpus: {} roots", paths.len());
}

#[test]
fn cost_symbol_overlay_borrows_base_and_keeps_replacement_semantics() {
    let span = parser::parse_expression("symbols.tal", "x")
        .unwrap()
        .span
        .clone();
    let base = (0..20_000)
        .map(|i| {
            let name = format!("name_{i}");
            (
                name.clone(),
                Symbol {
                    generated: name,
                    public: true,
                    span: span.clone(),
                },
            )
        })
        .collect::<BTreeMap<_, _>>();
    let mut scope = SymbolScope::borrowed(&base);
    for i in 0..20_000 {
        assert_eq!(scope[&format!("name_{i}")].generated, format!("name_{i}"));
    }
    let previous = scope
        .insert(
            "name_0".into(),
            Symbol {
                generated: "changed".into(),
                public: false,
                span,
            },
        )
        .unwrap();
    assert_eq!(previous.generated, "name_0");
    assert_eq!(scope["name_0"].generated, "changed");
    assert_eq!(base["name_0"].generated, "name_0");
}
