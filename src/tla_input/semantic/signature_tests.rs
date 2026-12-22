use super::{graph::*, levels::*, signatures::*, source::*, *};
use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering},
};

#[path = "signature_expression_tests.rs"]
mod expressions;
#[path = "signature_fixture_tests.rs"]
mod fixtures;
#[path = "signature_rule_tests.rs"]
mod rules;

static NEXT: AtomicUsize = AtomicUsize::new(0);
struct Folder(PathBuf);
impl Folder {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "s23-p05-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }
    fn module(&self, name: &str, body: &str) -> PathBuf {
        let path = self.0.join(format!("{name}.tla"));
        fs::write(&path, format!("---- MODULE {name} ----\n{body}\n====\n")).unwrap();
        super::test_modules::keep(&path);
        path
    }
}
impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/tla-input")
        .join(name)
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
fn produce(path: &Path) -> (SourceGraph, ScopeGraph, LevelGraph) {
    let source = SourceGraph::produce(path, profile(path));
    assert!(source.diagnostics.is_empty(), "{:?}", source.diagnostics);
    let scope = ScopeGraph::produce_instances(&source);
    assert_eq!(scope.errors().count(), 0, "{:?}", scope.diagnostics);
    let levels = LevelGraph::produce(&source, &scope);
    assert!(
        levels.internal_faults.is_empty(),
        "{:?}",
        levels.internal_faults
    );
    super::measured_diagnostics::inline(&source, &scope, Some(&levels));
    (source, scope, levels)
}
fn model(name: &str) -> (SourceGraph, ScopeGraph, LevelGraph) {
    produce(&fixture(&format!("semantic/signatures/{name}.tla")))
}
fn symbol(g: &ScopeGraph, name: &str) -> SymbolId {
    g.symbols
        .iter()
        .find(|s| s.name == name && matches!(s.kind, SymbolKind::Operator | SymbolKind::Statement))
        .unwrap()
        .id
}
fn summary<'a>(g: &ScopeGraph, l: &'a LevelGraph, name: &str) -> &'a LevelSummary {
    l.definitions[symbol(g, name).0].exact().unwrap()
}
#[track_caller]
fn clean(l: &LevelGraph) {
    assert!(!l.has_errors(), "{:?}", l.diagnostics);
}
#[track_caller]
fn diagnostic(l: &LevelGraph, rule: LevelRule, at: (usize, usize), message: &str) {
    assert!(
        l.diagnostics.iter().any(|d| d.rule == rule
            && (d.span.at.line, d.span.at.col) == at
            && d.message == message),
        "Expected {rule:?} at {at:?}: {message}\n{:?}",
        l.diagnostics
    );
}
fn ceiling(name: &str, argument: usize) -> String {
    format!(
        "Level error in applying operator {name}:\nThe level of argument {argument} exceeds the maximum level allowed by the operator."
    )
}

#[track_caller]
fn diagnostic_extent(l: &LevelGraph, at: (usize, usize, usize, usize), message: &str) {
    let d = l
        .diagnostics
        .iter()
        .find(|d| d.message == message && (d.span.at.line, d.span.at.col) == (at.0, at.1))
        .unwrap();
    let text = fs::read_to_string(d.span.at.file.as_ref()).unwrap();
    let end = &text[..d.span.bytes.end];
    let line = end.bytes().filter(|b| *b == b'\n').count() + 1;
    let col = end.rsplit('\n').next().unwrap().len();
    assert_eq!((line, col), (at.2, at.3), "{:?}", d);
}

#[test]
fn l2_table_and_atoms() {
    use Level::*;
    let rows: &[(&str, Level, &[Level], bool)] = &[
        ("TRUE", Constant, &[], false),
        ("FALSE", Constant, &[], false),
        ("BOOLEAN", Constant, &[], false),
        ("STRING", Constant, &[], false),
        ("=", Constant, &[Action, Action], true),
        ("/=", Constant, &[Action, Action], true),
        ("\\in", Constant, &[Action, Action], true),
        ("\\notin", Constant, &[Action, Action], true),
        ("\\subseteq", Constant, &[Action, Action], true),
        ("\\", Constant, &[Action, Action], true),
        ("\\cap", Constant, &[Action, Action], true),
        ("\\cup", Constant, &[Action, Action], true),
        ("\\X", Constant, &[Action, Action], true),
        ("SUBSET", Constant, &[Action], true),
        ("UNION", Constant, &[Action], true),
        ("DOMAIN", Constant, &[Action], true),
        ("~", Constant, &[Temporal], true),
        ("/\\", Constant, &[Temporal, Temporal], true),
        ("\\/", Constant, &[Temporal, Temporal], true),
        ("=>", Constant, &[Temporal, Temporal], true),
        ("<=>", Constant, &[Temporal, Temporal], true),
        ("'", Action, &[State], false),
        ("ENABLED", State, &[Action], false),
        ("UNCHANGED", Action, &[State], false),
        ("\\cdot", Action, &[Action, Action], false),
        ("$SquareAct", Action, &[Action, State], false),
        ("$AngleAct", Action, &[Action, State], false),
        ("[]", Temporal, &[Temporal], false),
        ("<>", Temporal, &[Temporal], false),
        ("~>", Temporal, &[Temporal, Temporal], false),
        ("-+->", Temporal, &[Temporal, Temporal], false),
        ("$WF", Temporal, &[State, Action], false),
        ("$SF", Temporal, &[State, Action], false),
        ("$SetEnumerate", Constant, &[Action, Action], true),
        ("$Tuple", Constant, &[Action, Action], true),
        ("$SetOfAll", Constant, &[Action], true),
        ("$SetOfFcns", Constant, &[Action, Action], true),
        ("$SetOfRcds", Constant, &[Action], true),
        ("$FcnApply", Constant, &[Action, Action], true),
        ("$RcdSelect", Constant, &[Action, Constant], true),
        ("$FcnConstructor", Constant, &[Temporal], true),
        ("$RcdConstructor", Constant, &[Temporal], true),
        ("$NonRecursiveFcnSpec", Constant, &[Temporal], true),
        ("$RecursiveFcnSpec", Constant, &[Temporal], true),
        (
            "$IfThenElse",
            Constant,
            &[Temporal, Temporal, Temporal],
            true,
        ),
        ("$Case", Constant, &[Temporal, Temporal], true),
        ("$ConjList", Constant, &[Temporal, Temporal], true),
        ("$DisjList", Constant, &[Temporal, Temporal], true),
        ("$Except", Constant, &[Action, Action], true),
        ("$SubsetOf", Constant, &[Action], true),
        ("$BoundedChoose", Constant, &[Action], true),
        ("$UnboundedChoose", Constant, &[Action], true),
        ("$BoundedExists", Constant, &[Temporal], true),
        ("$BoundedForall", Constant, &[Temporal], true),
        ("$UnboundedExists", Constant, &[Temporal], true),
        ("$UnboundedForall", Constant, &[Temporal], true),
        ("$TemporalForall", Temporal, &[Temporal], false),
        ("$TemporalExists", Temporal, &[Temporal], false),
    ];
    for (name, base, ceilings, weighted) in rows {
        let id = super::language::lookup(name).unwrap().0;
        let actual = super::level_language::signature(id, ceilings.len());
        assert_eq!(actual.base, *base, "{name}");
        assert_eq!(actual.ceilings.as_slice(), *ceilings, "{name}");
        assert_eq!(actual.weights, vec![*weighted; ceilings.len()], "{name}");
    }
    let folder = Folder::new();
    let (_, g, l) = produce(&folder.module(
        "Atoms",
        "CONSTANT C\nVARIABLE x\nA == 0\nB == \"s\"\nD == C\nV == x\nP == x'",
    ));
    clean(&l);
    for name in ["A", "B", "D"] {
        assert_eq!(summary(&g, &l, name).level, Constant);
    }
    assert_eq!(summary(&g, &l, "V").level, State);
    assert_eq!(summary(&g, &l, "P").level, Action);
}

#[test]
fn id_k_and_parameter_bounds() {
    let (_, g, l) = model("ExpressionCeilings");
    clean(&l);
    for (name, weight, maximum, level, leibniz) in [
        ("Id", true, Level::Temporal, Level::Constant, true),
        ("K", false, Level::Temporal, Level::Constant, true),
        ("Prime", false, Level::State, Level::Action, false),
        ("Unchanged", false, Level::State, Level::Action, false),
        ("Enabled", false, Level::Action, Level::State, false),
    ] {
        let id = symbol(&g, name);
        let formal = g.symbol(id).formals[0];
        let s = summary(&g, &l, name);
        assert_eq!(s.weights[&formal], weight, "{name}");
        assert_eq!(s.maxima[&formal], maximum, "{name}");
        assert_eq!(s.leibniz[&formal], leibniz, "{name}");
        assert_eq!(s.level, level, "{name}");
        assert!(!s.all_parameters.contains(&formal));
    }
    assert_eq!(summary(&g, &l, "Ignored").level, Level::Constant);
    assert_eq!(summary(&g, &l, "Function").level, Level::Temporal);
}
