use super::{
    ResolverKind, ResolverProfile, StandardArchive,
    graph::ScopeGraph,
    levels::LevelGraph,
    measured_diagnostics::{assert_case, cases, packet6_cases},
    source::SourceGraph,
};
use serde_json::Value;
use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicUsize, Ordering},
};

static NEXT: AtomicUsize = AtomicUsize::new(0);
struct Folder(PathBuf);
impl Drop for Folder {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn replay(case: &Value) {
    let folder = Folder(std::env::temp_dir().join(format!(
        "s23-measured-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    )));
    fs::create_dir_all(&folder.0).unwrap();
    for (name, bytes) in case["sources"].as_object().unwrap() {
        fs::write(folder.0.join(name), bytes.as_str().unwrap()).unwrap();
    }
    let root = folder
        .0
        .join(format!("{}.tla", case["module"].as_str().unwrap()));
    let mut profile = ResolverProfile::local(
        ResolverKind::RetainedPinned,
        folder.0.clone(),
        StandardArchive::reference(),
    );
    profile.append_shipped_overlay();
    let source = SourceGraph::produce(&root, profile);
    let scope = ScopeGraph::produce_instances(&source);
    let levels = LevelGraph::produce_obligations(&source, &scope);
    assert_case(case, &source, &scope, Some(&levels));
}

#[test]
fn s23_p06_full_measured_sets() {
    assert!(!packet6_cases().is_empty());
    for case in packet6_cases() {
        assert!(case["evidence"].as_str().unwrap().starts_with("MEASURED "));
        replay(case);
    }
}

fn packet(prefix: &str, expected: usize) {
    let selected: Vec<_> = cases()
        .iter()
        .filter(|c| c["test"].as_str().unwrap().starts_with(prefix) && c.get("gap").is_none())
        .collect();
    assert_eq!(selected.len(), expected);
    for case in selected {
        replay(case);
    }
}

mod s23_p03_scope {
    use super::*;
    #[test]
    fn full_measured_sets() {
        packet("s23_p03_scope", 173);
    }
    #[test]
    fn known_gap_measured_originals() {
        let gaps: Vec<_> = cases().iter().filter(|c| c.get("gap").is_some()).collect();
        assert_eq!(gaps.len(), 9);
        for case in gaps {
            replay(case);
        }
    }
}
mod s23_p04_instances {
    use super::*;
    #[test]
    fn full_measured_sets() {
        packet("s23_p04_instances", 88);
    }
}
mod s23_p05_signatures {
    use super::*;
    #[test]
    fn full_measured_sets() {
        packet("s23_p05_signatures", 28);
    }
}
