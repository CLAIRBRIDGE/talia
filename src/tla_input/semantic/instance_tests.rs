use super::{graph::*, source::*, *};
use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering},
};

#[path = "instance_fixture_tests.rs"]
mod fixtures;
#[path = "instance_legacy_tests.rs"]
mod legacy;
#[path = "instance_measured_tests.rs"]
mod measured;
#[path = "instance_scope_tests.rs"]
mod scopes;

static NEXT: AtomicUsize = AtomicUsize::new(0);
struct Folder(PathBuf);
impl Folder {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "s23-p04-{}-{}",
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
fn produce(path: &Path) -> (SourceGraph, ScopeGraph) {
    let s = SourceGraph::produce(path, profile(path));
    assert!(s.diagnostics.is_empty(), "{:?}", s.diagnostics);
    let g = ScopeGraph::produce_instances(&s);
    super::measured_diagnostics::inline(&s, &g, None);
    (s, g)
}
fn model(name: &str, root: &str) -> (SourceGraph, ScopeGraph) {
    produce(&fixture(&format!("semantic/instances/{name}/{root}.tla")))
}
#[track_caller]
fn clean(g: &ScopeGraph) {
    assert_eq!(g.errors().count(), 0, "{:?}", g.diagnostics);
}
#[track_caller]
fn error(g: &ScopeGraph, rule: ScopeRule, text: &str) {
    assert!(
        g.errors().any(|d| d.rule == rule && d.message == text),
        "Expected {rule:?}: {text}\n{:?}",
        g.diagnostics
    );
}
fn module<'a>(s: &SourceGraph, g: &'a ScopeGraph, name: &str) -> &'a ModuleRecord {
    g.module(s.modules.iter().find(|m| m.name == name).unwrap().id)
        .unwrap()
}
fn kept(s: &SourceGraph, g: &ScopeGraph, owner: &str, name: &str) -> SymbolId {
    g.lookup(module(s, g, owner).context, name).unwrap()
}
fn site<'a>(s: &SourceGraph, g: &'a ScopeGraph, owner: &str, target: &str) -> &'a CheckedInstance {
    g.checked_instances
        .iter()
        .find(|i| {
            s.module(i.target).name == target && s.module(g.instances[i.id.0].owner).name == owner
        })
        .unwrap()
}
fn actual<'a>(g: &'a ScopeGraph, i: &'a CheckedInstance, name: &str) -> &'a Actual {
    i.actuals
        .iter()
        .find(|a| g.symbol(a.declaration).name == name)
        .unwrap()
}
fn actual_symbol(g: &ScopeGraph, a: &Actual) -> Option<SymbolId> {
    match a.value {
        ActualValue::Operator(ResolvedCallee::Source(s)) => Some(s),
        ActualValue::Expression(e) => match g.expressions[e.0].occurrence {
            Some(OccurrenceBinding::Bound(ResolvedCallee::Source(s))) => Some(s),
            _ => None,
        },
        _ => None,
    }
}
fn original_module<'a>(s: &'a SourceGraph, g: &ScopeGraph, symbol: SymbolId) -> &'a str {
    &s.modules
        .iter()
        .find(|m| m.source == g.symbol(symbol).original.source)
        .unwrap()
        .name
}
fn measured(name: &str) -> String {
    fs::read_to_string(fixture(&format!("semantic/instances/{name}/expected.txt"))).unwrap()
}
fn holds_one(name: &str) {
    let text = measured(name);
    assert!(text.contains("Model checking completed. No error has been found."));
    assert!(text.contains("1 distinct states found"));
}
