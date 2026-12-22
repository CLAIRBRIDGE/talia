use super::*;

#[test]
fn folder_and_library_order() {
    let folder = Folder::new();
    let root = folder.write("spec/R.tla", "---- MODULE R ----\nEXTENDS L\n====\n");
    folder.write(
        "one/L.tla",
        "---- MODULE L ----\nEXTENDS D\nValue == TRUE\n====\n",
    );
    folder.write("one/D.tla", "---- MODULE D ----\nWrong == TRUE\n====\n");
    folder.write("two/L.tla", "---- MODULE L ----\nValue == FALSE\n====\n");
    folder.write("two/D.tla", "---- MODULE D ----\nRight == TRUE\n====\n");
    let mut p = ResolverProfile::local(
        ResolverKind::Main,
        root.parent().unwrap().into(),
        StandardArchive::reference(),
    );
    p.libraries = vec![
        SourceEntry::Directory(folder.0.join("one")),
        SourceEntry::Directory(folder.0.join("two")),
    ];
    let first = SourceGraph::produce(&root, p.clone());
    clean(&first);
    assert!(text(&first, "L").contains("Value == TRUE"));
    p.libraries.swap(0, 1);
    let second = SourceGraph::produce(&root, p.clone());
    clean(&second);
    assert!(text(&second, "L").contains("Value == FALSE"));
    fs::remove_file(folder.0.join("two/L.tla")).unwrap();
    let beside_referrer = SourceGraph::produce(&root, p.clone());
    clean(&beside_referrer);
    assert!(text(&beside_referrer, "L").contains("Value == TRUE"));
    assert!(text(&beside_referrer, "D").contains("Right == TRUE"));
    folder.write(
        "spec/L.tla",
        "---- MODULE L ----\nEXTENDS D\nLocal == TRUE\n====\n",
    );
    let local = SourceGraph::produce(&root, p.clone());
    clean(&local);
    assert!(text(&local, "L").contains("Local == TRUE"));
    assert!(text(&local, "D").contains("Right == TRUE"));
    fs::remove_file(folder.0.join("spec/L.tla")).unwrap();
    p.libraries.swap(0, 1);
    folder.write("spec/D.tla", "---- MODULE D ----\nSpec == TRUE\n====\n");
    let mirror = SourceGraph::produce(&root, p);
    clean(&mirror);
    assert!(text(&mirror, "D").contains("Spec == TRUE"));
    let mut p = ResolverProfile::local(
        ResolverKind::Main,
        root.parent().unwrap().into(),
        StandardArchive::reference(),
    );
    p.libraries = vec![SourceEntry::Resources {
        identity: "L-only".into(),
        modules: vec![Resource::new(
            "L",
            "L-only/L.tla",
            fs::read(folder.0.join("one/L.tla")).unwrap().as_slice(),
        )],
    }];
    clean(&SourceGraph::produce(&root, p));
    let paired = produce(
        &fixture("semantic/lookup/library/LibraryOrder.tla"),
        ResolverKind::Main,
    );
    clean(&paired);
    assert_eq!(names(&paired), set(&["LibraryOrder", "L"]));
}

#[test]
fn header_mismatch_and_identity() {
    let path = fixture("semantic/lookup/header/HeaderMismatch.tla");
    let graph = produce(&path, ResolverKind::Main);
    assert_eq!(graph.diagnostics.len(), 1);
    assert_eq!(graph.diagnostics[0].rule, SourceRule::M4);
    assert_eq!(
        graph.diagnostics[0].message,
        "File name 'L' does not match the name 'Other' of the top level module it contains."
    );
    assert!(matches!(
        graph.edges[0].resolution,
        EdgeResolution::InvalidSource
    ));
    let folder = Folder::new();
    let root = folder.write("Case.tla", "---- MODULE case ----\n====\n");
    let graph = produce(&root, ResolverKind::Main);
    assert!(graph.root.is_none());
    assert_eq!(
        graph.diagnostics[0].message,
        "File name 'Case' does not match the name 'case' of the top level module it contains."
    );
    folder.write(
        "Case.tla",
        "---- MODULE Case ----\nEXTENDS D\nINSTANCE D\n====\n",
    );
    folder.write("D.tla", "---- MODULE Wrong ----\n====\n");
    let invalid = produce(&root, ResolverKind::Main);
    assert_eq!(invalid.sources.len(), 2);
    assert_eq!(invalid.diagnostics.len(), 1);
    assert!(
        invalid
            .edges
            .iter()
            .all(|e| e.resolution == EdgeResolution::InvalidSource)
    );
    folder.write("D.tla", "---- MODULE D ----\n====\n");
    let graph = produce(&root, ResolverKind::Main);
    clean(&graph);
    assert_eq!(graph.sources.len(), 2);
    assert_eq!(graph.edges[0].resolution, graph.edges[1].resolution);
    for record in &graph.sources {
        assert_eq!(record.byte_digest, crate::hash::checksum(&record.bytes));
        assert!(record.selected_block.is_some());
        assert!(std::sync::Arc::ptr_eq(&record.profile, &graph.profile));
    }
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(folder.0.join("D.tla"), folder.0.join("Alias.tla")).unwrap();
        for order in ["D, Alias", "Alias, D"] {
            folder.write(
                "Case.tla",
                &format!("---- MODULE Case ----\nEXTENDS {order}\n====\n"),
            );
            let aliases = produce(&root, ResolverKind::Main);
            assert_eq!(names(&aliases), set(&["Case", "D"]));
            assert_eq!(aliases.diagnostics.len(), 1);
            assert_eq!(
                aliases.diagnostics[0].message,
                "File name 'Alias' does not match the name 'D' of the top level module it contains."
            );
            let d = aliases.source(named(&aliases, "D").source);
            let alias = aliases
                .sources
                .iter()
                .find(|s| s.path.ends_with("/Alias.tla"))
                .unwrap();
            assert_eq!(d.identity, alias.identity);
            assert!(std::sync::Arc::ptr_eq(&d.bytes, &alias.bytes));
        }
    }
}

#[test]
fn explicit_profiles_and_frozen_bytes() {
    let folder = Folder::new();
    let original =
        "notes `é`\r\n---- MODULE R ----\r\nEXTENDS L, Naturals\r\n====\r\nignored `é`\n";
    let root = folder.write("R.tla", original);
    let mut p = profile(&folder.0, ResolverKind::Main);
    p.classpath.push(SourceEntry::Resources {
        identity: "cp".into(),
        modules: vec![
            Resource::new("L", "cp/L.tla", b"---- MODULE L ----\n====\n"),
            Resource::new(
                "Naturals",
                "cp/Naturals.tla",
                b"---- MODULE Naturals ----\nWrong == TRUE\n====\n",
            ),
        ],
    });
    p.companion_archives.push("explicit-companion".into());
    p.override_classes.push(OverrideClass {
        module: "L".into(),
        class_identity: "classes/L".into(),
        byte_digest: Some("recorded-class-digest".into()),
        support_boundary: Some("unsupported call convention".into()),
    });
    let graph = SourceGraph::produce(&root, p.clone());
    clean(&graph);
    assert_eq!(text(&graph, "R"), original);
    let source = graph.source(named(&graph, "R").source);
    let block = source.selected_block.clone().unwrap();
    assert_eq!(&original[block.start..block.start + 4], "----");
    assert_eq!(graph.edges[0].span.at.line, 3);
    assert_eq!(&original[graph.edges[0].span.bytes.clone()], "L");
    assert!(matches!(
        &graph.source(named(&graph, "L").source).origin,
        SourceOrigin::Classpath(_)
    ));
    assert!(matches!(
        &graph.source(named(&graph, "Naturals").source).origin,
        SourceOrigin::StandardArchive(_)
    ));
    assert_eq!(
        graph.profile.override_classes[0]
            .support_boundary
            .as_deref(),
        Some("unsupported call convention")
    );
    assert_eq!(graph.profile.companion_archives, ["explicit-companion"]);
    assert!(!graph.profile.overlays.is_empty());
    p.libraries.insert(
        0,
        SourceEntry::Resources {
            identity: "earlier-library".into(),
            modules: vec![Resource::new(
                "Naturals",
                "earlier-library/Naturals.tla",
                b"---- MODULE Naturals ----\nLibrary == TRUE\n====\n",
            )],
        },
    );
    for overlay in &mut p.overlays {
        overlay.library_index += 1;
    }
    let library_standard = SourceGraph::produce(&root, p.clone());
    clean(&library_standard);
    assert!(text(&library_standard, "Naturals").contains("Library == TRUE"));
    assert!(matches!(
        &library_standard
            .source(named(&library_standard, "Naturals").source)
            .origin,
        SourceOrigin::Library(_)
    ));
    let mut resolver = super::super::resolver::Resolver::default();
    let frozen = resolver
        .file(&root, SourceOrigin::SpecificationFolder)
        .unwrap()
        .unwrap();
    folder.write("R.tla", "changed after first read");
    let again = resolver
        .file(&root, SourceOrigin::SpecificationFolder)
        .unwrap()
        .unwrap();
    assert!(std::sync::Arc::ptr_eq(&frozen.bytes, &again.bytes));
    #[cfg(unix)]
    {
        let alias = folder.0.join("alias.tla");
        std::os::unix::fs::symlink(&root, &alias).unwrap();
        let alias = resolver
            .file(&alias, SourceOrigin::SpecificationFolder)
            .unwrap()
            .unwrap();
        assert_eq!(alias.identity, frozen.identity);
        assert!(std::sync::Arc::ptr_eq(&alias.bytes, &frozen.bytes));
    }
    assert_eq!(text(&graph, "R"), original);
    p.kind = ResolverKind::Unsupported("distributed".into());
    let unknown = SourceGraph::produce(&root, p);
    assert_eq!(unknown.diagnostics[0].rule, SourceRule::M7);
    assert!(unknown.sources.is_empty());
}
