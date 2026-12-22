use super::{graph::*, source::*, *};
use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering},
};

#[path = "scope_expression_tests.rs"]
mod expressions;
#[path = "scope_fixture_tests.rs"]
mod fixtures;
static NEXT: AtomicUsize = AtomicUsize::new(0);
struct Folder(PathBuf);
impl Folder {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "s23-p03-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }
    fn write(&self, name: &str, text: &str) -> PathBuf {
        let path = self.0.join(name);
        fs::write(&path, text).unwrap();
        path
    }
    fn module(&self, name: &str, body: &str) -> PathBuf {
        let path = self.write(
            &format!("{name}.tla"),
            &format!("---- MODULE {name} ----\n{body}\n====\n"),
        );
        super::test_modules::keep(&path);
        path
    }
}
impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn profile(path: &Path) -> ResolverProfile {
    let mut p = ResolverProfile::local(
        ResolverKind::RetainedPinned,
        path.parent().unwrap().into(),
        StandardArchive::reference(),
    );
    p.append_shipped_overlay();
    p
}
fn produce(path: &Path) -> (SourceGraph, ScopeGraph) {
    let source = SourceGraph::produce(path, profile(path));
    let bound = ScopeGraph::produce(&source);
    super::measured_diagnostics::inline(&source, &bound, None);
    (source, bound)
}
fn inline(body: &str) -> (SourceGraph, ScopeGraph) {
    let folder = Folder::new();
    produce(&folder.module("R", body))
}
fn clean(g: &ScopeGraph) {
    assert_eq!(g.errors().count(), 0, "{:?}", g.diagnostics);
}
#[track_caller]
fn error(g: &ScopeGraph, rule: ScopeRule, text: &str) {
    assert!(
        g.errors().any(|d| d.rule == rule && d.message == text),
        "Expected {rule:?}: {text}\nDiagnostics: {:?}\nGaps: {:?}",
        g.diagnostics,
        g.gaps
    );
}
fn root<'a>(s: &SourceGraph, g: &'a ScopeGraph) -> &'a ModuleRecord {
    g.module(s.root.unwrap()).unwrap()
}
fn kept(s: &SourceGraph, g: &ScopeGraph, name: &str) -> SymbolId {
    g.lookup(root(s, g).context, name).unwrap()
}
fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/tla-input")
        .join(name)
}

#[test]
fn ordered_definitions_and_declarations() {
    let (s, g) = inline("Unused == Later\nLater == TRUE");
    error(&g, ScopeRule::S1, "Unknown operator: `Later'.");
    let (s2, g2) = inline("Later == TRUE\nUnused == Later");
    clean(&g2);
    let later = kept(&s2, &g2, "Later");
    assert!(g2.expressions.iter().any(|e| matches!(e.occurrence,
        Some(OccurrenceBinding::Bound(ResolvedCallee::Source(id))) if id == later)));
    assert_ne!(kept(&s, &g, "Unused"), kept(&s, &g, "Later"));
    let (s, g) = inline("VARIABLE x\nVARIABLE x\nCONSTANT F(_)\nCONSTANT F(_, _)");
    let warning = g
        .diagnostics
        .iter()
        .find(|d| d.severity == Severity::Warning)
        .unwrap();
    assert_eq!(warning.kept, Some(kept(&s, &g, "x")));
    assert_ne!(warning.kept, warning.ignored);
    assert_eq!(
        warning.message,
        "Multiple declarations or definitions for symbol x.  \nThis duplicates the one at line 2, col 10 to line 2, col 10 of module R."
    );
    assert_eq!(g.errors().filter(|d| d.rule == ScopeRule::S3).count(), 1);
    let (_, g) = inline("CONSTANT a\nVARIABLE a\na == 1");
    error(&g, ScopeRule::S4, "Operator a already defined or declared.");
    let (s, g) = inline("a == 0\nLOCAL a == 1");
    assert_eq!(g.symbol(kept(&s, &g, "a")).visibility, Visibility::Public);
    assert!(root(&s, &g).exports.contains(&kept(&s, &g, "a")));
    let (_, g) = inline("LOCAL a == 0\nLOCAL a == 1");
    error(&g, ScopeRule::S4, "Operator a already defined or declared.");
}

#[test]
fn extends_order_and_identity() {
    let folder = Folder::new();
    folder.module("A", "CONSTANT a\nLOCAL Hidden == 0\nValue == 0");
    folder.module("B", "VARIABLE a\nValue == 1");
    for (order, expected) in [("A, B", "A"), ("B, A", "B")] {
        let (s, g) = produce(&folder.module("R", &format!("EXTENDS {order}")));
        clean(&g);
        let symbol = g.symbol(kept(&s, &g, "a"));
        assert_eq!(s.module(symbol.owner).name, expected);
        assert!(g.lookup(root(&s, &g).context, "Hidden").is_none());
        assert_eq!(g.diagnostics.len(), 2);
        assert!(
            g.diagnostics
                .iter()
                .all(|d| d.rule == ScopeRule::S2 && d.severity == Severity::Warning)
        );
        assert_eq!(
            s.module(g.symbol(kept(&s, &g, "Value")).owner).name,
            expected
        );
    }
    folder.module("Same", "Value == 0");
    let (_, g) = produce(&folder.module("R", "EXTENDS A, Same"));
    clean(&g);
    assert_eq!(
        g.diagnostics.len(),
        1,
        "equal printed bodies are distinct originals"
    );
    folder.module("C", "a == 0");
    let (_, g) = produce(&folder.module("R", "EXTENDS A, C"));
    assert!(g.errors().any(|d| d.rule == ScopeRule::S2));
    folder.module("D", "Only == TRUE");
    folder.module("Left", "EXTENDS D");
    folder.module("Right", "EXTENDS D");
    let (s, g) = produce(&folder.module("R", "EXTENDS Left, Right"));
    clean(&g);
    assert!(g.diagnostics.is_empty());
    let only = kept(&s, &g, "Only");
    assert_eq!(s.module(g.symbol(only).owner).name, "D");
    let (_, g) = produce(&folder.module("R", "EXTENDS C\nLOCAL a == 1"));
    error(&g, ScopeRule::S4, "Operator a already defined or declared.");
    folder.module("A", "VARIABLE a");
    let (s, g) = produce(&folder.module("R", "EXTENDS A\nVARIABLE a"));
    clean(&g);
    assert_eq!(s.module(g.symbol(kept(&s, &g, "a")).owner).name, "A");
    assert!(root(&s, &g).exports.contains(&kept(&s, &g, "a")));
}

#[test]
fn statements_and_builtin_source_identity() {
    let (s, g) = inline("THEOREM T == TRUE\nT == 1");
    error(&g, ScopeRule::S4, "Operator T already defined or declared.");
    assert_eq!(g.symbol(kept(&s, &g, "T")).kind, SymbolKind::Statement);
    assert_eq!(g.statements[0].symbol, Some(kept(&s, &g, "T")));
    let (_, g) = inline("EXTENDS Naturals\nGood == 0 + 1 <= 2");
    clean(&g);
    for operator in ["+", "\\leq"] {
        let id = g.symbols.iter().find(|s| s.name == operator).unwrap().id;
        assert!(g.expressions.iter().any(|e| matches!(e.occurrence,
            Some(OccurrenceBinding::Bound(ResolvedCallee::Source(s))) if s == id)));
    }
    let (_, g) = inline("NoImport == Nat");
    error(&g, ScopeRule::S1, "Unknown operator: `Nat'.");
    let (_, g) = inline("CONSTANT BOOLEAN");
    error(
        &g,
        ScopeRule::S3,
        "Multiply-defined symbol 'BOOLEAN': this definition or declaration conflicts \nwith the one at In module --TLA+ BUILTINS--.",
    );
}
