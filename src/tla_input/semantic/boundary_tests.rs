use super::{bindings::CfgRole, graph::SymbolKind};
use crate::tla_input::{Refusal, RefusalKind, load};
use serde_json::Value;
use std::path::{Path, PathBuf};

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/tla-input")
        .join(name)
}

fn refusal(tla: &str, cfg: &str) -> Refusal {
    match load::load(&fixture(tla), &fixture(cfg)) {
        Ok(_) => panic!("{tla} imports; TLC's parser rejects it"),
        Err(refusal) => refusal,
    }
}

fn assert_refusal(r: &Refusal, file: &str, line: usize, col: usize, message: &str) {
    assert_eq!(r.kind, RefusalKind::ParserCheck, "{r}");
    assert!(r.place.file.ends_with(file), "{r}");
    assert_eq!((r.place.line, r.place.col), (line, col), "{r}");
    assert_eq!(r.message, message, "{r}");
}

#[test]
fn measured_root_probes_refuse_with_tlc_first_error() {
    let roots: Vec<Value> = serde_json::from_str(include_str!(
        "../../../tests/fixtures/tla-input/semantic/measured-roots.json"
    ))
    .unwrap();
    for root in [
        "Round3Hole",
        "Round3Hole2",
        "Round4N2",
        "Round4N3",
        "RefuseAssumeState",
        "RefuseOpArgShape",
        "RefuseRealDiv",
        "Round3BodyError",
    ] {
        let case = roots
            .iter()
            .find(|c| c["root"] == format!("{root}.tla"))
            .unwrap();
        assert_eq!(case["clean"], false, "{root}: TLC's parser rejects it");
        let first = &case["diagnostics"][0];
        let place = first["place"].as_array().unwrap();
        let r = refusal(&format!("{root}.tla"), &format!("{root}.cfg"));
        assert_refusal(
            &r,
            &format!("{}.tla", first["module"].as_str().unwrap()),
            place[0].as_u64().unwrap() as usize,
            place[1].as_u64().unwrap() as usize,
            first["message"].as_str().unwrap(),
        );
    }
}

#[test]
fn measured_probes_refuse_with_tlc_reasons() {
    let hole = "Level error in instantiating module 'HoleLib':\nThe level of the expression or operator substituted for 'Op' \nmust be at most 0.";
    let r = refusal(
        "semantic/instances/LevelHoles/Hole.tla",
        "semantic/instances/LevelHoles/Hole.cfg",
    );
    assert_refusal(&r, "HoleMid.tla", 5, 1, hole);
    let r = refusal(
        "semantic/instances/LevelHoles/Hole2.tla",
        "semantic/instances/LevelHoles/Hole2.cfg",
    );
    assert_refusal(&r, "Hole2Mid.tla", 5, 1, hole);
    let r = refusal(
        "semantic/instances/MissingActual/R.tla",
        "semantic/instances/MissingActual/R.cfg",
    );
    assert_eq!(r.kind, RefusalKind::ParserCheck, "{r}");
    assert!(r.place.file.ends_with("Mid.tla"), "{r}");
    assert!(
        r.message.starts_with("Substitution missing for symbol a"),
        "{r}"
    );
    let r = refusal(
        "semantic/scope/DomainOrder/DomainOrder.tla",
        "semantic/scope/DomainOrder/DomainOrder.cfg",
    );
    assert_refusal(&r, "DomainOrder.tla", 2, 29, "Unknown operator: `i'.");
    let r = refusal(
        "semantic/scope/ForwardUse/ForwardUse.tla",
        "semantic/scope/ForwardUse/ForwardUse.cfg",
    );
    assert_refusal(&r, "ForwardUse.tla", 2, 11, "Unknown operator: `Later'.");
    let r = refusal(
        "semantic/scope/LabelParams/LabelParams.tla",
        "semantic/scope/LabelParams/LabelParams.cfg",
    );
    assert_refusal(
        &r,
        "LabelParams.tla",
        2,
        23,
        "Label P must contain formal parameter `i'.",
    );
    let r = refusal(
        "semantic/lookup/header/HeaderMismatch.tla",
        "semantic/lookup/header/HeaderMismatch.cfg",
    );
    assert_refusal(
        &r,
        "header/L.tla",
        1,
        13,
        "File name 'L' does not match the name 'Other' of the top level module it contains.",
    );
    let r = refusal(
        "semantic/boundaries/r5/R.tla",
        "semantic/boundaries/r5/R.cfg",
    );
    assert_refusal(
        &r,
        "R.tla",
        5,
        26,
        "Cannot find source file for module Missing imported in module R.\n(talia: Missing: a module that is neither in this folder, nor in TALIA_TLA_LIBRARY, nor shipped with talia)",
    );
}

#[test]
fn table_modules_without_a_source_are_profile_gaps() {
    use super::{ResolverProfile, checked::CheckedGraph};
    for name in crate::tla_input::sources::TABLE_MODULES {
        assert!(crate::tla_input::load::is_standard(name));
        let folder = std::env::temp_dir().join(format!("s23-table-{name}-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let root = folder.join("T.tla");
        std::fs::write(&root, format!("---- MODULE T ----\nEXTENDS {name}\n====\n")).unwrap();
        let graph =
            CheckedGraph::seal_with(&root, ResolverProfile::import_with(folder.clone(), None));
        let missing = graph
            .source
            .edges
            .iter()
            .any(|e| e.name == *name && e.resolution == super::source::EdgeResolution::Missing);
        assert_eq!(missing, super::boundary::profile_gap(&graph), "{name}");
        assert!(
            super::boundary::errors(&graph).is_empty(),
            "{name}: {:?}",
            super::boundary::errors(&graph)
        );
        std::fs::remove_dir_all(&folder).unwrap();
    }
}

#[test]
fn agreeing_probes_still_import() {
    for probe in ["r1", "r2", "r4"] {
        let tla = fixture(&format!("semantic/boundaries/{probe}/R.tla"));
        let imported = crate::tla_input::import(&tla, Some(&tla.with_extension("cfg")));
        assert!(imported.is_ok(), "{probe}: {:?}", imported.err());
    }
}

fn model(tla: &str, cfg: &str) -> load::Model {
    load::load(&fixture(tla), &fixture(cfg)).unwrap_or_else(|r| panic!("{tla}: {r}"))
}

fn root_roles_bridge(m: &load::Model) {
    let b = m.checked.boundary.as_ref().unwrap();
    for e in &b.cfg {
        if matches!(e.role, CfgRole::ScopedName | CfgRole::ScopedValue) {
            continue;
        }
        let Some(symbol) = e.symbol else {
            assert!(!m.defs.contains_key(&e.name), "cfg {} unbound", e.name);
            assert!(
                !m.constants.iter().any(|(n, _, _)| *n == e.name),
                "cfg {} unbound",
                e.name
            );
            continue;
        };
        assert_eq!(e.module, m.checked.root.as_ref().map(|r| r.module));
        assert_eq!(e.legacy.as_deref(), Some(e.name.as_str()), "{}", e.name);
        assert_eq!(m.checked.scope.symbol(symbol).name, e.name);
    }
}

#[test]
fn scoped_cfg_targets_bind_owned_definition_copies() {
    for (tla, cfg, module, name) in [
        ("Inst.tla", "InstScoped.cfg", "InstBase", "Step"),
        ("ScopedVal.tla", "ScopedVal.cfg", "ScopedValM", ""),
    ] {
        let m = model(tla, cfg);
        root_roles_bridge(&m);
        let b = m.checked.boundary.as_ref().unwrap();
        let scoped: Vec<_> = b
            .cfg
            .iter()
            .filter(|e| matches!(e.role, CfgRole::ScopedName | CfgRole::ScopedValue))
            .collect();
        assert!(!scoped.is_empty(), "{cfg}");
        for e in scoped {
            let id = e
                .symbol
                .unwrap_or_else(|| panic!("{cfg}: {} unbound", e.name));
            let s = m.checked.scope.symbol(id);
            assert_eq!(m.checked.source.module(s.owner).name, module);
            assert!(name.is_empty() || e.name == name);
            assert!(
                !e.copies.is_empty(),
                "{cfg}: {} has no instance copy",
                e.name
            );
            for copy in &e.copies {
                assert!(m.checked.scoped.copies[&id].iter().any(|(_, c)| c == copy));
            }
        }
    }
}

#[test]
fn cfg_unread_family_binds_through_the_gateway() {
    for cfg in [
        "CfgUnreadApp",
        "CfgUnreadChoose",
        "CfgUnreadDead",
        "CfgUnreadDeadOk",
        "CfgUnreadFun",
        "CfgUnreadInt",
        "CfgUnreadOk",
        "CfgUnreadRec",
        "CfgUnreadSet",
    ] {
        let m = model("CfgUnread.tla", &format!("{cfg}.cfg"));
        root_roles_bridge(&m);
        let b = m.checked.boundary.as_ref().unwrap();
        let replaced = b.cfg.iter().find(|e| e.role == CfgRole::Replaced).unwrap();
        let s = m.checked.scope.symbol(replaced.symbol.unwrap());
        assert_eq!((s.name.as_str(), s.kind), ("C", SymbolKind::Constant));
    }
    let g = super::checked::CheckedGraph::seal(&fixture("CfgUnread.tla"));
    let root = g.root.as_ref().unwrap().module;
    let c = g.scope.symbol(g.cfg_binding("C").unwrap());
    assert_eq!((c.kind, c.owner), (SymbolKind::Constant, root));
    let r = refusal("CfgUnread.tla", "CfgUnreadScope.cfg");
    assert_eq!(r.kind, RefusalKind::Unsupported, "{r}");
    assert!(
        r.message.contains("which is not a definition of CfgUnread"),
        "{r}"
    );
}

#[test]
fn annotation_targets_and_instance_controls() {
    for (tla, cfg) in [
        ("Annot.tla", "Annot.cfg"),
        ("AnnotInst.tla", "AnnotInst.cfg"),
        ("AnnotInstNamed.tla", "AnnotInstNamed.cfg"),
    ] {
        let path = fixture(tla);
        let result = load::load(&path, &fixture(cfg));
        let Ok(m) = result else {
            assert_eq!(tla, "AnnotInstNamed.tla", "{:?}", result.err());
            continue;
        };
        let b = m.checked.boundary.as_ref().unwrap();
        assert!(!b.annotations.is_empty(), "{tla}");
        for a in &b.annotations {
            let id = a
                .symbol
                .unwrap_or_else(|| panic!("{tla}: annotation {} unbound", a.name));
            assert_eq!(m.checked.scope.symbol(id).name, a.name);
        }
    }
}

#[test]
fn shadow_dom_keeps_bound_and_global_identities_distinct() {
    for cfg in ["ShadowDom.cfg", "ShadowDomBound.cfg", "ShadowDomParam.cfg"] {
        let m = model("ShadowDom.tla", cfg);
        root_roles_bridge(&m);
        let g = &m.checked;
        let global = g.cfg_binding("S").unwrap();
        let named_s: Vec<_> = g.scope.symbols.iter().filter(|s| s.name == "S").collect();
        assert!(named_s.len() >= 3, "global S, parameter S, bound S");
        assert!(named_s.iter().any(|s| s.kind == SymbolKind::Formal));
        assert!(named_s.iter().any(|s| s.kind == SymbolKind::Bound));
        assert_eq!(g.scope.symbol(global).kind, SymbolKind::Operator);
    }
}

#[test]
fn measure_families_keep_their_bindings() {
    let root = fixture("");
    let mut checked = 0;
    for entry in std::fs::read_dir(&root).unwrap() {
        let path = entry.unwrap().path();
        let stem = path.file_stem().unwrap().to_string_lossy().into_owned();
        let measure = ["FileMeasure", "SigMeasure", "Measure"]
            .iter()
            .any(|p| stem.starts_with(p));
        if !measure
            || path.extension().is_none_or(|e| e != "tla")
            || !path.with_extension("cfg").is_file()
        {
            continue;
        }
        if let Ok(m) = load::load(&path, &path.with_extension("cfg")) {
            root_roles_bridge(&m);
            for a in &m.checked.boundary.as_ref().unwrap().annotations {
                assert!(a.symbol.is_some(), "{stem}: annotation {} unbound", a.name);
            }
            checked += 1;
        }
    }
    assert!(checked >= 10, "measure fixtures read: {checked}");
}
