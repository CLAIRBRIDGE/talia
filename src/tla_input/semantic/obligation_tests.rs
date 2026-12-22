use super::{graph::*, levels::LevelGraph, signatures::*, source::*, *};
use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
    sync::{
        OnceLock,
        atomic::{AtomicUsize, Ordering},
    },
};

#[path = "obligation_fixture_tests.rs"]
mod fixtures;
#[path = "operator_prediction_tests.rs"]
mod predictions_b;
static NEXT: AtomicUsize = AtomicUsize::new(0);
struct Folder(PathBuf);
impl Folder {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "s23-p06-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&path).unwrap();
        Self(path)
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
fn predictions() -> &'static [Value] {
    static CASES: OnceLock<Vec<Value>> = OnceLock::new();
    CASES.get_or_init(|| {
        let mut cases = super::measured_diagnostics::packet6_cases().to_vec();
        assert!(
            cases
                .iter()
                .all(|c| c["evidence"].as_str().unwrap().starts_with("MEASURED "))
        );
        let pending: Vec<Value> = serde_json::from_str(include_str!(
            "../../../tests/fixtures/tla-input/semantic/predicted6b.json"
        ))
        .unwrap();
        assert!(pending.iter().all(|c| {
            let evidence = c["evidence"].as_str().unwrap();
            evidence == "PREDICTION" || evidence.starts_with("MEASURED ")
        }));
        cases.extend(pending);
        cases
    })
}
fn check_facts(case: &Value, source: &SourceGraph, scope: &ScopeGraph, levels: &LevelGraph) {
    let Some(check) = case.get("check") else {
        return;
    };
    if let Some(modules) = check["constancy"].as_object() {
        for (name, expected) in modules {
            let module = source.modules.iter().find(|m| m.name == *name).unwrap();
            let actual = match levels.module_levels[&module.id].constancy {
                ModuleConstancy::Constant => "Constant",
                ModuleConstancy::Nonconstant => "Nonconstant",
                ModuleConstancy::RetainedGap(_) => "RetainedGap",
            };
            assert_eq!(actual, expected.as_str().unwrap(), "{name}: {case}");
        }
    }
    if let Some(expected) = check["has_pending"].as_bool() {
        assert_eq!(!levels.pending_instances.is_empty(), expected, "{case}");
    }
    if check["deferred"].as_bool() == Some(true) {
        assert!(
            scope
                .checked_instances
                .iter()
                .flat_map(|i| &i.actuals)
                .any(|a| a.arity == ActualArity::DeferredArity
                    && Some(a.declared_arity) != a.actual_arity)
        );
        assert!(
            levels
                .obligation_gaps
                .iter()
                .any(|g| g.reason.contains("arity differs"))
        );
    }
    if check["exact_copies"].as_bool() == Some(true) {
        for copy in &scope.instance_copies {
            assert!(
                matches!(levels.definitions[copy.copy.0], SourceLevel::Exact(_)),
                "{case}: {:?}",
                levels.obligation_gaps
            );
        }
    }
    if check["no_formal_constraints"].as_bool() == Some(true) {
        for instance in &scope.checked_instances {
            let facts = &levels.instance_levels[&instance.id].known;
            for formal in &instance.formals {
                assert!(!facts.upper_bounds.contains_key(formal));
                assert!(facts.minima.keys().all(|p| p.operator != *formal));
                assert!(
                    facts
                        .links
                        .iter()
                        .all(|l| l.parameter != *formal && l.position.operator != *formal)
                );
            }
        }
    }
    if let Some(expected) = check["levels"].as_object() {
        for (name, level) in expected {
            let symbol = scope.symbols.iter().find(|s| s.name == *name).unwrap();
            assert_eq!(
                levels.definitions[symbol.id.0].exact().unwrap().level as u8,
                level.as_u64().unwrap() as u8
            );
        }
    }
    if let Some(name) = check["non_leibniz_copy"].as_str() {
        let symbol = scope.symbols.iter().find(|s| s.name == name).unwrap();
        assert!(
            !levels.definitions[symbol.id.0]
                .exact()
                .unwrap()
                .is_leibniz()
        );
    }
    if check["non_leibniz_true_flag"].as_bool() == Some(true) {
        assert!(levels.instance_levels.values().all(|i| i.correct));
        assert!(!levels.diagnostics.is_empty());
    }
    if check["recursive_gaps"].as_bool() == Some(true) {
        assert_eq!(levels.recursive_rounds.len(), 2);
        for round in &levels.recursive_rounds {
            assert!(
                round
                    .summaries
                    .iter()
                    .any(|(_, level)| matches!(level, SourceLevel::RetainedGap(_)))
            );
        }
    }
    if let Some(kind) = check["known_pending"].as_str() {
        assert!(
            levels.pending_instances.iter().any(|p| match kind {
                "minimum" => p.known_minimum.is_some(),
                "link" => p.known_link.is_some(),
                "bound" => p.known_bound.is_some(),
                _ => false,
            }),
            "{case}"
        );
    }
}
fn run(name: &str) {
    let test = format!("s23_p06_obligations::{name}");
    let mut count = 0;
    let mut snapshots = Vec::new();
    for case in predictions().iter().filter(|c| c["test"] == test) {
        count += 1;
        assert_eq!(case["case"], count);
        let folder = Folder::new();
        for (file, text) in case["sources"].as_object().unwrap() {
            fs::write(folder.0.join(file), text.as_str().unwrap()).unwrap();
            if let Some(path) = case["fixture"].as_str() {
                assert_eq!(
                    fs::read_to_string(fixture(path).parent().unwrap().join(file)).unwrap(),
                    text.as_str().unwrap()
                );
            }
        }
        let root = case["module"].as_str().unwrap();
        let path = folder.0.join(format!("{root}.tla"));
        if let Some(cfg) = case["cfg"].as_str() {
            fs::write(path.with_extension("cfg"), cfg).unwrap();
        }
        super::test_modules::keep(&path);
        snapshots.push((case, folder, path));
    }
    assert!(count > 0);
    for (case, _folder, path) in snapshots {
        let source = SourceGraph::produce(&path, profile(&path));
        let scope = ScopeGraph::produce_instances(&source);
        let levels = LevelGraph::produce_obligations(&source, &scope);
        super::measured_diagnostics::assert_case(case, &source, &scope, Some(&levels));
        assert_eq!(levels.expressions.len(), scope.expressions.len());
        assert_eq!(levels.definitions.len(), scope.symbols.len());
        assert_eq!(levels.module_levels.len(), scope.modules.len());
        assert_eq!(levels.instance_levels.len(), scope.checked_instances.len());
        for pending in &levels.pending_instances {
            assert!(!pending.gaps.is_empty(), "{case}: {pending:?}");
            assert!(
                scope
                    .checked_instances
                    .iter()
                    .any(|i| i.id == pending.instance && i.target == pending.target)
            );
        }
        check_facts(case, &source, &scope, &levels);
    }
}
macro_rules! cases {
    ($($test:ident),+ $(,)?) => { $(#[test] fn $test() { run(stringify!($test)); })+ };
}
cases!(
    recursive_gap_controls,
    recursive_actual_capability,
    measured_hole_and_hole2,
    measured_n2,
    measured_r2,
    measured_r4,
    copied_signatures,
    ceilings_and_constancy_mirrors,
    capability_minima,
    direct_and_two_hop_links,
    non_leibniz_actuals,
    own_local_and_inherited_private,
    theorem_and_ignored_let_context,
    retained_gap_controls,
    retained_gap_composition,
    instance_formals_and_let,
    fixture_pairs,
);
