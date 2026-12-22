use super::*;
use std::collections::{BTreeMap, BTreeSet};

fn enumerate(folder: &Path, extension: &str, files: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(folder).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            enumerate(&path, extension, files);
        } else if path.extension().is_some_and(|e| e == extension) {
            files.push(path);
        }
    }
}

fn invocations(files: &[PathBuf], cfgs: &[PathBuf]) -> BTreeMap<PathBuf, Vec<PathBuf>> {
    let mut result: BTreeMap<PathBuf, Vec<PathBuf>> = BTreeMap::new();
    let mut external = BTreeSet::new();
    for cfg in cfgs {
        if cfg.starts_with(fixture("").join("propfair")) {
            continue;
        }
        let stem = cfg.file_stem().unwrap().to_string_lossy();
        if stem.starts_with("FnPoint") {
            for path in files.iter().filter(|m| {
                m.parent() == cfg.parent()
                    && m.file_stem()
                        .unwrap()
                        .to_string_lossy()
                        .starts_with("FnPoint")
            }) {
                result.entry(path.clone()).or_default().push(cfg.clone());
            }
        } else if cfg.parent() == Some(fixture("fairguard").as_path()) && stem.starts_with("Prem") {
            result
                .entry(fixture("fairguard/FairPrem.tla"))
                .or_default()
                .push(cfg.clone());
        } else if *cfg == fixture("CfgView.cfg") {
            result
                .entry(fixture("CfgCons.tla"))
                .or_default()
                .push(cfg.clone());
        } else if let Some(path) = files
            .iter()
            .filter(|m| {
                m.parent() == cfg.parent()
                    && stem.starts_with(m.file_stem().unwrap().to_string_lossy().as_ref())
            })
            .max_by_key(|m| m.file_stem().unwrap().len())
        {
            result.entry(path.clone()).or_default().push(cfg.clone());
        } else {
            external.insert(cfg.strip_prefix(fixture("")).unwrap().to_path_buf());
        }
    }
    assert_eq!(
        external,
        [
            "smaller/CoffeeCan3000Beans.cfg",
            "smaller/MCKVSSafetyLarge.cfg",
            "smaller/MCKVSSafetyMedium.cfg",
            "smaller/bosco.cfg"
        ]
        .into_iter()
        .map(PathBuf::from)
        .collect()
    );
    result
}

fn instance_error(g: &ScopeGraph, d: &SemanticDiagnostic) -> bool {
    matches!(d.rule, ScopeRule::S8 | ScopeRule::S9 | ScopeRule::S10)
        || g.instances.iter().any(|i| {
            i.span.at.file == d.span.at.file
                && i.span.bytes.start <= d.span.bytes.start
                && d.span.bytes.end <= i.span.bytes.end
        })
}

#[test]
fn every_fixture_module() {
    let base = fixture("");
    let mut files = Vec::new();
    let mut cfgs = Vec::new();
    enumerate(&base, "tla", &mut files);
    enumerate(&base, "cfg", &mut cfgs);
    files.sort();
    cfgs.sort();
    assert!(files.len() >= 642);
    let calls = invocations(&files, &cfgs);
    let mut faults = Vec::new();
    let mut checked = 0usize;
    let mut report = BTreeSet::new();
    for path in &files {
        let mut p = profile(path);
        if let Some(library) = crate::tla_input::sources::library_folder() {
            p.libraries.insert(0, SourceEntry::Directory(library));
            for overlay in &mut p.overlays {
                overlay.library_index += 1;
            }
        }
        let s = SourceGraph::produce(path, p);
        let g = ScopeGraph::produce_instances(&s);
        structural(&s, &g);
        assert_eq!(
            s.modules.len(),
            g.modules.len(),
            "{}: unfinished module",
            path.display()
        );
        report.extend(legacy::differences(
            &s,
            &g,
            path,
            calls
                .get(path)
                .and_then(|v| v.first())
                .map(PathBuf::as_path),
        ));
        if super::super::measured_roots::needs_absent_library(&s) {
            continue;
        }
        let found: Vec<_> = g
            .errors()
            .filter(|d| instance_error(&g, d))
            .map(|d| super::super::measured_diagnostics::diagnostic(&s, d))
            .collect();
        checked += 1;
        faults.extend(super::super::measured_roots::unmeasured(path, &found));
    }
    eprintln!(
        "instance audit\n{}",
        report.into_iter().collect::<Vec<_>>().join("\n")
    );
    assert!(checked > 0, "must audit fixture modules");
    assert!(
        faults.is_empty(),
        "Instance errors that TLC's parser does not give, or unmeasured modules:\n{}",
        faults.join("\n")
    );
}

fn structural(source: &SourceGraph, g: &ScopeGraph) {
    for (index, context) in g.contexts.iter().enumerate() {
        assert_eq!(context.id.0, index);
        assert!(context.parent.is_none_or(|p| p.0 < index));
        let mut names = BTreeSet::new();
        for (name, symbol) in &context.entries {
            assert!(names.insert(super::super::syntax::canonical(name)));
            assert!(symbol.0 < g.symbols.len());
        }
    }
    for (index, symbol) in g.symbols.iter().enumerate() {
        assert_eq!(symbol.id.0, index);
        assert!(symbol.scope.0 < g.contexts.len());
        assert!(symbol.body.is_none_or(|e| e.0 < g.expressions.len()));
        assert!(symbol.formals.iter().all(|s| s.0 < g.symbols.len()));
        source.module(symbol.owner);
    }
    for (index, expr) in g.expressions.iter().enumerate() {
        assert_eq!(expr.id.0, index);
        assert!(expr.children.iter().all(|e| e.0 < g.expressions.len()));
        assert!(expr.binders.iter().all(|s| s.0 < g.symbols.len()));
        let raw = &source.module(expr.written_module).raw;
        assert!(
            expr.span.bytes.start <= expr.span.bytes.end && expr.span.bytes.end <= raw.text.len()
        );
        assert!(
            raw.text.is_char_boundary(expr.span.bytes.start)
                && raw.text.is_char_boundary(expr.span.bytes.end)
        );
    }
    let mut checked = BTreeSet::new();
    for i in &g.checked_instances {
        assert!(checked.insert(i.id));
        assert!(i.id.0 < g.instances.len());
        assert_eq!(g.instances[i.id.0].target, Some(i.target));
        assert_eq!(g.instances[i.id.0].site, i.site);
        assert!(i.site.0 < g.contexts.len());
        let mut declarations = BTreeSet::new();
        for a in &i.actuals {
            assert!(declarations.insert(a.declaration));
            assert_eq!(a.scope, i.site);
            assert!(matches!(
                g.symbol(a.declaration).kind,
                SymbolKind::Constant | SymbolKind::Variable
            ));
            if a.arity == ActualArity::DeferredArity {
                assert_eq!(a.origin, ActualOrigin::Default);
                assert_ne!(Some(a.declared_arity), a.actual_arity);
            }
        }
        for export in &i.exports {
            let symbol = g.symbol(*export);
            assert_eq!(g.lookup(i.insertion_scope, &symbol.name), Some(*export));
            assert!(!matches!(
                symbol.kind,
                SymbolKind::Constant | SymbolKind::Variable
            ));
        }
        for copy in &i.copies {
            assert_eq!(copy.instance, i.id);
            assert!(copy.source.0 < g.symbols.len() && copy.copy.0 < g.symbols.len());
            if copy.private {
                assert_eq!(g.symbol(copy.copy).visibility, Visibility::Local);
                assert!(!i.exports.contains(&copy.copy));
            }
        }
        assert!(matches!(i.coverage, Coverage::RetainedGap(_)));
        assert!(
            i.pending_levels
                .iter()
                .all(|p| p.instance == i.id && p.target == i.target && !p.gaps.is_empty())
        );
    }
    for (index, i) in g.instances.iter().enumerate() {
        assert_eq!(i.id.0, index);
        assert!(i.site.0 < g.contexts.len());
        if !checked.contains(&i.id) {
            assert!(matches!(i.coverage, Coverage::RetainedGap(_)));
        }
    }
}
