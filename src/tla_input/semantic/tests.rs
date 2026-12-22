use super::{source::*, *};
use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering},
};

#[path = "fixture_tests.rs"]
mod fixtures;
#[path = "graph_tests.rs"]
mod graph;
#[path = "selection_tests.rs"]
mod selection;

static NEXT: AtomicUsize = AtomicUsize::new(0);
struct Folder(PathBuf);
impl Folder {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "s23-p02-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }
    fn write(&self, relative: &str, text: &str) -> PathBuf {
        let path = self.0.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, text).unwrap();
        path
    }
}
impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn fixture(relative: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/tla-input")
        .join(relative)
}
fn profile(folder: &Path, kind: ResolverKind) -> ResolverProfile {
    let mut profile = ResolverProfile::local(kind, folder.into(), StandardArchive::reference());
    profile.append_shipped_overlay();
    profile
}
fn produce(path: &Path, kind: ResolverKind) -> SourceGraph {
    SourceGraph::produce(path, profile(path.parent().unwrap(), kind))
}
fn names(graph: &SourceGraph) -> BTreeSet<String> {
    graph.modules.iter().map(|m| m.name.clone()).collect()
}
fn named<'a>(graph: &'a SourceGraph, name: &str) -> &'a SourceModule {
    graph.modules.iter().find(|m| m.name == name).unwrap()
}
fn text<'a>(graph: &'a SourceGraph, name: &str) -> &'a str {
    std::str::from_utf8(&graph.source(named(graph, name).source).bytes).unwrap()
}
fn set(names: &[&str]) -> BTreeSet<String> {
    names.iter().map(|n| (*n).into()).collect()
}
fn clean(graph: &SourceGraph) {
    assert!(graph.diagnostics.is_empty(), "{:?}", graph.diagnostics);
}
