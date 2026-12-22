use super::{
    checked::{AssumptionProvenance, CheckedGraph},
    graph::*,
    support::{EvaluationSupport, JavaOverride, OverrideSupport},
};
use crate::tla_input::ast::Kind;
use std::{
    fs,
    path::{Path, PathBuf},
};

struct Folder(PathBuf);
impl Folder {
    fn new(name: &str) -> Self {
        let path = std::env::temp_dir().join(format!("s23-p07-{name}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }
    fn module(&self, name: &str, body: &str) -> PathBuf {
        let path = self.0.join(format!("{name}.tla"));
        fs::write(&path, format!("---- MODULE {name} ----\n{body}\n====\n")).unwrap();
        path
    }
}
impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn symbol<'g>(g: &'g CheckedGraph, module: &str, name: &str) -> &'g SymbolRecord {
    g.scope
        .symbols
        .iter()
        .find(|s| s.name == name && g.source.module(s.owner).name == module)
        .unwrap_or_else(|| panic!("no symbol {module}.{name}"))
}

fn binary<'g>(g: &'g CheckedGraph, op: &str) -> &'g ResolvedExpr {
    g.scope
        .expressions
        .iter()
        .find(
            |e| matches!(&e.syntax, Some(s) if matches!(&s.kind, Kind::Binary(o, _, _) if o == op)),
        )
        .unwrap_or_else(|| panic!("no {op} expression"))
}

#[test]
fn unsupported_random_subset_and_absent_versus_loaded_mappings() {
    let f = Folder::new("random");
    let root = f.module(
        "R",
        "EXTENDS Randomization, Naturals\nVARIABLE x\nInit == x \\in RandomSubset(1, 1..3)\nNext == x' = x",
    );
    let g = CheckedGraph::seal(&root);
    assert!(g.scope.errors().next().is_none());
    let random = g
        .support_of(symbol(&g, "Randomization", "RandomSubset").id)
        .unwrap();
    let EvaluationSupport::RetainedUnsupported(reason) = &random.evaluation else {
        panic!("RandomSubset: {:?}", random.evaluation)
    };
    assert_eq!(
        reason.text,
        "RandomSubset of the module Randomization: the module exists only as Java code in TLC (census V3)"
    );
    let JavaOverride::Loaded {
        class_identity,
        mapped_method,
        support,
        ..
    } = &random.java
    else {
        panic!("RandomSubset has a loaded class: {:?}", random.java)
    };
    assert_eq!(class_identity, "tlc2.module.Randomization");
    assert_eq!(mapped_method, "RandomSubset");
    assert_eq!(support, &OverrideSupport::Unsupported(reason.clone()));
    let plus = g.support_of(symbol(&g, "Naturals", "+").id).unwrap();
    assert!(
        matches!(&plus.java, JavaOverride::Loaded { mapped_method, support: OverrideSupport::Supported { .. }, .. } if mapped_method == "Plus")
    );
    assert!(
        matches!(&plus.evaluation, EvaluationSupport::Native(e) if e.module == "Naturals" && e.operator == "+")
    );
    let init = g.support_of(symbol(&g, "R", "Init").id).unwrap();
    assert_eq!(init.java, JavaOverride::None);
    assert_eq!(init.evaluation, EvaluationSupport::Text);
}

#[test]
fn scoped_copies_and_root_context() {
    let f = Folder::new("copies");
    f.module("M", "CONSTANT c\nOp == c");
    let root = f.module("R", "I == INSTANCE M WITH c <- 1\nUse == I!Op");
    let g = CheckedGraph::seal(&root);
    let op = symbol(&g, "M", "Op").id;
    let copies = &g.scoped.copies[&op];
    assert_eq!(copies.len(), 1);
    let root_context = g.root.as_ref().unwrap();
    assert_eq!(g.source.module(root_context.module).name, "R");
    let owned = &g.scoped.owned[&root_context.module];
    assert!(owned.contains(&symbol(&g, "R", "Use").id));
    assert!(!owned.contains(&copies[0].1));
    assert_eq!(g.cfg_binding("Use"), Some(symbol(&g, "R", "Use").id));
    assert_eq!(g.cfg_binding("Op"), None);
}

#[test]
fn own_and_extends_assumptions_without_instanced_false() {
    let f = Folder::new("assume");
    f.module("E", "ASSUME ETrue == TRUE");
    f.module("M", "ASSUME FALSE");
    let root = f.module("R", "EXTENDS E\nASSUME Own == 1 = 1\nI == INSTANCE M");
    let g = CheckedGraph::seal(&root);
    let names: Vec<_> = g
        .assumptions
        .iter()
        .map(|a| {
            (
                g.source.module(a.module).name.clone(),
                a.symbol.map(|s| g.scope.symbol(s).name.clone()),
                a.provenance,
            )
        })
        .collect();
    assert_eq!(
        names,
        [
            (
                "E".into(),
                Some("ETrue".into()),
                AssumptionProvenance::Extends
            ),
            ("R".into(), Some("Own".into()), AssumptionProvenance::Root),
        ]
    );
    assert!(g.assumptions.iter().all(|a| a.expression.is_some()));
}

#[test]
fn annotation_targets_bind_source_identities() {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/tla-input/Annot.tla");
    let model = crate::tla_input::load::load(&fixture, &fixture.with_extension("cfg")).unwrap();
    let g = &model.checked;
    let mut bound = 0;
    for declared in &model.declared {
        let name = match &declared.target {
            crate::tla_input::annot::Target::Variable(n)
            | crate::tla_input::annot::Target::Constant(n)
            | crate::tla_input::annot::Target::Operator(n) => n,
            crate::tla_input::annot::Target::Module => continue,
        };
        let id = g
            .annotation_binding(&declared.at.file, name)
            .unwrap_or_else(|| panic!("annotation target {name}"));
        assert_eq!(&g.scope.symbol(id).name, name);
        bound += 1;
    }
    assert_eq!(bound, 4, "Node, seen, up, IsUp");
}

#[test]
fn language_and_source_operators_stay_distinct() {
    let f = Folder::new("dispatch");
    let root = f.module("R", "EXTENDS Naturals\nA == 1 + 2\nB == {1} \\cup {2}");
    let g = CheckedGraph::seal(&root);
    let dispatch = |e: &ResolvedExpr| g.dispatch.iter().find(|d| d.expression == e.id).unwrap();
    let plus = dispatch(binary(&g, "+"));
    assert_eq!(
        plus.callee,
        ResolvedCallee::Source(symbol(&g, "Naturals", "+").id)
    );
    assert!(matches!(&plus.support, Some(EvaluationSupport::Native(_))));
    let cup = dispatch(binary(&g, "\\cup"));
    assert!(matches!(cup.callee, ResolvedCallee::Language(_)));
    assert!(cup.support.is_none());
}
