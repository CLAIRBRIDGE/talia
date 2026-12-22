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

#[test]
fn every_fixture_module() {
    let base = fixture("");
    let mut files = Vec::new();
    let mut cfgs = Vec::new();
    enumerate(&base, "tla", &mut files);
    enumerate(&base, "cfg", &mut cfgs);
    files.sort();
    cfgs.sort();
    assert!(files.len() >= 650);
    let _ = invocations(&files, &cfgs);
    let mut unexpected = BTreeSet::new();
    let mut checked = 0usize;
    for path in &files {
        let mut p = profile(path);
        if let Some(library) = crate::tla_input::sources::library_folder() {
            p.libraries.insert(0, SourceEntry::Directory(library));
            for overlay in &mut p.overlays {
                overlay.library_index += 1;
            }
        }
        let source = SourceGraph::produce(path, p);
        let scope = ScopeGraph::produce_instances(&source);
        let levels = LevelGraph::produce(&source, &scope);
        assert!(
            levels.internal_faults.is_empty(),
            "{}: {:?}",
            path.display(),
            levels.internal_faults
        );
        assert_eq!(levels.expressions.len(), scope.expressions.len());
        assert_eq!(levels.definitions.len(), scope.symbols.len());
        assert_eq!(source.modules.len(), scope.modules.len());
        for copy in &scope.instance_copies {
            assert!(matches!(
                levels.definitions[copy.copy.0],
                SourceLevel::RetainedGap(_)
            ));
        }
        for gap in &levels.gaps {
            assert!(!gap.reason.is_empty());
            match gap.subject {
                LevelSubject::Definition(s) => {
                    assert!(s.0 < scope.symbols.len());
                }
                LevelSubject::Expression(e) => {
                    assert!(e.0 < scope.expressions.len());
                }
            }
        }
        if super::super::measured_roots::needs_absent_library(&source) {
            continue;
        }
        let found: Vec<_> = levels
            .diagnostics
            .iter()
            .map(|d| super::super::measured_diagnostics::diagnostic(&source, d))
            .collect();
        checked += 1;
        unexpected.extend(super::super::measured_roots::unmeasured(path, &found));
    }
    assert!(checked > 0);
    assert!(
        unexpected.is_empty(),
        "Level errors that TLC's parser does not give, or unmeasured modules:\n{}",
        unexpected.into_iter().collect::<Vec<_>>().join("\n")
    );
}
