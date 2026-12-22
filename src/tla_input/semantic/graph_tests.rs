use super::*;

#[test]
fn diamond_and_cycles() {
    let graph = produce(
        &fixture("semantic/lookup/diamond/Diamond.tla"),
        ResolverKind::Main,
    );
    clean(&graph);
    assert_eq!(names(&graph), set(&["Diamond", "B", "C", "D"]));
    let incoming: Vec<_> = graph.edges.iter().filter(|e| e.name == "D").collect();
    assert_eq!(incoming.len(), 2);
    assert_eq!(incoming[0].resolution, incoming[1].resolution);
    assert_eq!(incoming[0].kind, DependencyKind::Extends);
    assert_eq!(incoming[1].kind, DependencyKind::Instance);
    let graph = produce(
        &fixture("semantic/lookup/cycle/Cycle.tla"),
        ResolverKind::Main,
    );
    assert_eq!(graph.diagnostics.len(), 1);
    assert_eq!(graph.diagnostics[0].rule, SourceRule::M6);
    assert!(
        graph
            .edges
            .iter()
            .any(|e| e.kind == DependencyKind::Instance && e.name == "Cycle")
    );
    assert!(
        graph.diagnostics[0]
            .message
            .starts_with("Circular dependency among .tla files; dependency cycle is:\n\n  ")
    );
    assert_eq!(graph.diagnostics[0].path.len(), 2);
    let folder = Folder::new();
    let root = folder.write("A.tla", "---- MODULE A ----\nEXTENDS B\n====\n");
    folder.write("B.tla", "---- MODULE B ----\nEXTENDS A\n====\n");
    let graph = produce(&root, ResolverKind::Main);
    assert_eq!(graph.diagnostics.len(), 1);
    assert_eq!(graph.diagnostics[0].rule, SourceRule::M6);
    assert_eq!(graph.edges.len(), 2);
}

#[test]
fn measured_r5_and_missing_control() {
    let path = fixture("semantic/lookup/r5/R.tla");
    let graph = produce(&path, ResolverKind::Main);
    assert_eq!(graph.diagnostics.len(), 1);
    let expected =
        include_str!("../../../tests/fixtures/tla-input/semantic/lookup/r5/expected.txt")
            .trim_end();
    assert_eq!(graph.diagnostics[0].message, expected);
    assert_eq!(graph.diagnostics[0].rule, SourceRule::M4);
    let edge = &graph.edges[0];
    assert_eq!(edge.name, "Missing");
    assert_eq!(edge.kind, DependencyKind::Instance);
    assert_eq!(edge.resolution, EdgeResolution::Missing);
    assert_eq!(edge.span.at.line, 5);
    assert_eq!(&text(&graph, "R")[edge.span.bytes.clone()], "Missing");
    let folder = Folder::new();
    let root = folder.write("R.tla", &fs::read_to_string(&path).unwrap());
    folder.write("Missing.tla", "---- MODULE Missing ----\n====\n");
    let supplied = produce(&root, ResolverKind::Main);
    clean(&supplied);
    assert_eq!(names(&supplied), set(&["R", "Missing"]));
    let paired = produce(
        &fixture("semantic/lookup/missing/MissingControl.tla"),
        ResolverKind::Main,
    );
    clean(&paired);
    assert_eq!(names(&paired), set(&["MissingControl", "Missing"]));
    let missing = produce(&folder.0.join("Absent.tla"), ResolverKind::Main);
    assert_eq!(
        missing.diagnostics[0].message,
        "Cannot find source file for module Absent."
    );
}

#[test]
fn executable_edges_and_proof_gap() {
    let folder = Folder::new();
    let root = folder.write(
        "R.tla",
        r#"---- MODULE R ----
EXTENDS E
LOCAL INSTANCE L WITH P <- LET J == INSTANCE W IN TRUE
I(x) == INSTANCE U WITH P <- LET K == INSTANCE V IN TRUE
Unused == LET A == INSTANCE A1 WITH P <- LET B == INSTANCE B1 IN TRUE IN TRUE
Text == "INSTANCE StringOnly"
\* INSTANCE CommentOnly
THEOREM T == TRUE
PROOF BY DEF INSTANCE ProofOnly
THEOREM S == ASSUME NEW P PROVE TRUE
PROOF OMITTED
---- MODULE Inner ----
INSTANCE InnerOnly
====
====
"#,
    );
    for name in ["E", "L", "W", "U", "V", "A1", "B1"] {
        folder.write(
            &format!("{name}.tla"),
            &format!("---- MODULE {name} ----\n====\n"),
        );
    }
    let graph = produce(&root, ResolverKind::Main);
    clean(&graph);
    assert_eq!(
        names(&graph),
        set(&["R", "E", "L", "W", "U", "V", "A1", "B1"])
    );
    assert_eq!(graph.edges.len(), 7);
    assert!(graph.gaps.iter().any(|g| g.rule == SourceRule::M1));
    assert!(graph.gaps.iter().any(|g| g.rule == SourceRule::M2));
    for edge in &graph.edges {
        assert_eq!(&text(&graph, "R")[edge.span.bytes.clone()], edge.name);
        assert_eq!(edge.owner, graph.root.unwrap());
    }
}

#[test]
fn pinned_latermods_and_modnest() {
    let path = fixture("LaterMods.tla");
    let pinned = produce(&path, ResolverKind::RetainedPinned);
    clean(&pinned);
    assert!(names(&pinned).is_superset(&set(&["LaterMods", "LaterModsLimit", "LaterModsCounter"])));
    let root = pinned.source(named(&pinned, "LaterMods").source);
    for name in ["LaterModsLimit", "LaterModsCounter"] {
        let source = pinned.source(named(&pinned, name).source);
        assert_eq!(source.origin, SourceOrigin::PinnedLaterBlock);
        assert_eq!(source.identity, root.identity);
        assert!(std::sync::Arc::ptr_eq(&source.bytes, &root.bytes));
        assert_ne!(source.selected_block, root.selected_block);
        assert_eq!(source.byte_digest, root.byte_digest);
    }
    let main = produce(&path, ResolverKind::Main);
    assert!(!names(&main).contains("LaterModsLimit"));
    assert!(main.diagnostics.iter().any(|d| d.message
        == "Cannot find source file for module LaterModsLimit imported in module LaterMods."));
    let clash = produce(&fixture("LaterModsClash.tla"), ResolverKind::RetainedPinned);
    clean(&clash);
    assert_eq!(
        clash
            .source(named(&clash, "LaterModsClashLim").source)
            .origin,
        SourceOrigin::SpecificationFolder
    );
    let nested = produce(&fixture("ModNest.tla"), ResolverKind::RetainedPinned);
    clean(&nested);
    assert!(!names(&nested).contains("Inner"));
    assert!(
        nested
            .edges
            .iter()
            .any(|e| e.name == "Inner" && e.resolution == EdgeResolution::RetainedInner)
    );
    let folder = Folder::new();
    let root = folder.write(
        "R.tla",
        "---- MODULE R ----\n---- MODULE Inner ----\n====\nI == INSTANCE Inner\n====\n",
    );
    folder.write("Inner.tla", "---- MODULE Inner ----\n====\n");
    let collision = produce(&root, ResolverKind::Main);
    clean(&collision);
    assert_eq!(names(&collision), set(&["R"]));
    assert_eq!(collision.edges[0].resolution, EdgeResolution::RetainedInner);
    folder.write(
        "R.tla",
        "---- MODULE R ----\nEXTENDS Outer\nI == INSTANCE Inner\n====\n",
    );
    folder.write(
        "Outer.tla",
        "---- MODULE Outer ----\n---- MODULE Inner ----\n====\n====\n",
    );
    let extended = produce(&root, ResolverKind::Main);
    clean(&extended);
    assert_eq!(
        extended
            .edges
            .iter()
            .find(|e| e.name == "Inner")
            .unwrap()
            .resolution,
        EdgeResolution::RetainedInner
    );
    folder.write(
        "R.tla",
        "---- MODULE R ----\nINSTANCE Outer\nI == INSTANCE Inner\n====\n",
    );
    let instanced = produce(&root, ResolverKind::Main);
    clean(&instanced);
    assert!(matches!(
        instanced
            .edges
            .iter()
            .find(|e| e.name == "Inner")
            .unwrap()
            .resolution,
        EdgeResolution::Module(_)
    ));
}

#[test]
fn standard_bytes_and_ioutils() {
    let folder = Folder::new();
    let root = folder.write(
        "R.tla",
        "---- MODULE R ----\nEXTENDS SVG, Randomization, RealTime, Toolbox\n====\n",
    );
    let graph = produce(&root, ResolverKind::Main);
    clean(&graph);
    for line in include_str!("../../../libraries/tla/reference-5a47802/SHA256SUMS").lines() {
        let (digest, file) = line.split_once("  ").unwrap();
        let name = file.strip_suffix(".tla").unwrap();
        let source = graph.source(named(&graph, name).source);
        assert_eq!(source.byte_digest, digest, "{name}");
    }
    let svg = named(&graph, "SVG");
    let edge = graph
        .edges
        .iter()
        .find(|e| e.owner == svg.id && e.name == "IOUtils")
        .unwrap();
    assert_eq!(edge.kind, DependencyKind::Instance);
    let io = named(&graph, "IOUtils");
    assert_eq!(edge.resolution, EdgeResolution::Module(io.id));
    assert!(
        graph
            .edges
            .iter()
            .any(|e| e.owner == io.id && e.name == "SequencesExt")
    );
    assert!(matches!(
        &graph.source(io.source).origin,
        SourceOrigin::Overlay(_)
    ));
    assert_eq!(
        text(&graph, "IOUtils"),
        crate::tla_input::sources::shipped("IOUtils").unwrap()
    );
    let integers = named(&graph, "Integers");
    assert!(
        integers.raw.modules[0]
            .units
            .iter()
            .any(|u| matches!(&u.kind,
        crate::tla_input::raw::RawUnitKind::Definition(d) if d.name.text == "-."))
    );
    folder.write(
        "Naturals.tla",
        "---- MODULE Naturals ----\nNat == {1}\n====\n",
    );
    let overridden = produce(&root, ResolverKind::Main);
    clean(&overridden);
    assert!(text(&overridden, "Naturals").contains("Nat == {1}"));
    assert_eq!(
        overridden
            .source(named(&overridden, "Naturals").source)
            .origin,
        SourceOrigin::SpecificationFolder
    );
}
