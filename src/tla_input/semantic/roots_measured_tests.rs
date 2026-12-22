use super::{
    ResolverKind, ResolverProfile, SourceEntry, StandardArchive, graph::ScopeGraph,
    levels::LevelGraph, measured_diagnostics::diagnostic, source::SourceGraph,
};
use serde_json::{Value, json};
use std::{collections::BTreeSet, path::Path};

fn set(items: &[Value]) -> BTreeSet<String> {
    items.iter().map(Value::to_string).collect()
}

fn compare(path: &Path, case: &Value, gap: Option<&Value>) -> Result<(), String> {
    assert!(path.is_file(), "missing measured root: {}", path.display());
    let mut profile = ResolverProfile::local(
        ResolverKind::RetainedPinned,
        path.parent().unwrap().into(),
        StandardArchive::reference(),
    );
    profile.append_shipped_overlay();
    if let Some(library) = crate::tla_input::sources::library_folder() {
        profile.libraries.insert(0, SourceEntry::Directory(library));
        for overlay in &mut profile.overlays {
            overlay.library_index += 1;
        }
    }
    let source = SourceGraph::produce(path, profile);
    if super::measured_roots::needs_absent_library(&source) {
        eprintln!(
            "ROOT-NO-LIBRARY {}: a module of the library is absent in this run",
            case["root"]
        );
        return Ok(());
    }
    let scope = ScopeGraph::produce_instances(&source);
    let levels = LevelGraph::produce_obligations(&source, &scope);
    let mut actual: Vec<_> = scope
        .diagnostics
        .iter()
        .chain(&levels.diagnostics)
        .map(|d| diagnostic(&source, d))
        .collect();
    for d in &source.diagnostics {
        let module = source
            .modules
            .iter()
            .find(|m| m.raw.file.as_str() == d.span.at.file.as_ref());
        let end = module.and_then(|m| m.raw.text.get(..d.span.bytes.end));
        let (line, col) = if d.span.bytes.is_empty() {
            (d.span.at.line, d.span.at.col)
        } else if let Some(end) = end {
            (
                end.bytes().filter(|b| *b == b'\n').count() + 1,
                crate::tla_input::raw::parser_column(end, end.len()) - 1,
            )
        } else {
            (d.span.at.line, d.span.at.col)
        };
        let name = module.map(|m| m.name.clone()).unwrap_or_else(|| {
            Path::new(d.span.at.file.as_ref())
                .file_stem()
                .unwrap()
                .to_string_lossy()
                .into_owned()
        });
        actual.push(json!({"severity": "error", "module": name,
            "place": [d.span.at.line, d.span.at.col, line, col], "message": d.message}));
    }
    let actual = set(&actual);
    let reference = set(case["diagnostics"]
        .as_array()
        .expect("root diagnostics array"));
    let expected = if let Some(gap) = gap {
        assert_eq!(gap["root"], case["root"]);
        assert_eq!(
            source
                .module(source.root.expect("gap root must be loaded"))
                .name,
            gap["module"].as_str().expect("gap module")
        );
        for field in ["gap", "owner", "evidence"] {
            assert!(gap[field].as_str().is_some_and(|s| !s.is_empty()));
        }
        assert_eq!(set(gap["diagnostics"].as_array().unwrap()), reference);
        let today = set(gap["today"].as_array().expect("gap current full set"));
        assert_ne!(today, reference, "stale root gap: {}", case["root"]);
        today
    } else {
        reference
    };
    if actual != expected || !levels.internal_faults.is_empty() {
        return Err(format!(
            "{}\nAdditional: {:#?}\nMissing: {:#?}\nInternal faults: {:?}",
            case["root"],
            actual.difference(&expected).collect::<Vec<_>>(),
            expected.difference(&actual).collect::<Vec<_>>(),
            levels.internal_faults
        ));
    }
    if let Some(gap) = gap {
        eprintln!(
            "ROOT-LOOKUP-GAP {}: {} (owner: {})",
            gap["module"], gap["gap"], gap["owner"]
        );
    }
    Ok(())
}

#[test]
fn s23_roots_full_sets() {
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/tla-input");
    let cases: Vec<Value> = super::measured_roots::cases().values().cloned().collect();
    assert!(!cases.is_empty(), "measured roots must not be empty");
    let gaps: Vec<Value> = serde_json::from_str(include_str!(
        "../../../tests/fixtures/tla-input/semantic/root-gaps.json"
    ))
    .unwrap();
    let mut gap_roots = BTreeSet::new();
    for gap in &gaps {
        assert!(gap_roots.insert(gap["root"].as_str().expect("gap root")));
        assert!(
            cases
                .iter()
                .any(|case| case["root"] == gap["root"] && case.get("unparsed").is_none())
        );
    }
    let corpus = crate::test_tools::tla_examples::specifications();
    let mut seen = BTreeSet::new();
    let (mut fixture_count, mut corpus_count) = (0, 0);
    let (mut fixture_gaps, mut corpus_gaps, mut skipped_corpus, mut lookup_gaps) = (0, 0, 0, 0);
    let mut failures = Vec::new();
    for case in &cases {
        let root = case["root"].as_str().expect("root path");
        assert!(seen.insert(root), "duplicate measured root: {root}");
        let is_corpus = root.starts_with("corpus:");
        let expected = case["diagnostics"]
            .as_array()
            .expect("root diagnostics array");
        let clean = case["clean"].as_bool().expect("root clean flag");
        if let Some(unparsed) = case.get("unparsed") {
            let unparsed = unparsed.as_str().expect("unparsed root text");
            assert!(
                !unparsed.is_empty() && !clean,
                "invalid unparsed root: {root}"
            );
            if is_corpus {
                corpus_gaps += 1;
            } else {
                fixture_gaps += 1;
            }
            eprintln!("ROOT-UNPARSED {root}: {unparsed}");
            continue;
        }
        let path = if let Some(relative) = root.strip_prefix("corpus:") {
            let Some(folder) = &corpus else {
                skipped_corpus += 1;
                continue;
            };
            folder.join(relative)
        } else {
            fixtures.join(root)
        };
        assert_eq!(
            clean,
            expected.is_empty(),
            "inconsistent root measurement: {root}"
        );
        let gap = gaps.iter().find(|gap| gap["root"] == case["root"]);
        lookup_gaps += usize::from(gap.is_some());
        if let Err(failure) = compare(&path, case, gap) {
            failures.push(failure);
        }
        if is_corpus {
            corpus_count += 1;
        } else {
            fixture_count += 1;
        }
    }
    eprintln!(
        "Roots asserted: fixtures={fixture_count}, corpus={corpus_count}; \
        named ROOT-UNPARSED gaps: fixtures={fixture_gaps}, corpus={corpus_gaps}; \
        named lookup-profile gaps={lookup_gaps}; \
        corpus skipped without TALIA_TLA_EXAMPLES={skipped_corpus}"
    );
    assert!(fixture_count > 0, "no fixture roots asserted");
    assert!(
        failures.is_empty(),
        "full root diagnostic differences ({}):\n{}",
        failures.len(),
        failures.join("\n\n")
    );
}

const SANY_JAR_MODULES: [&str; 10] = [
    "Bags",
    "FiniteSets",
    "Integers",
    "Naturals",
    "Randomization",
    "RealTime",
    "Reals",
    "Sequences",
    "TLC",
    "Toolbox",
];

#[test]
fn s23_default_profile_refuses_only_what_tlc_rejects() {
    let archive: BTreeSet<_> = match super::StandardArchive::reference().entry {
        SourceEntry::Resources { modules, .. } => modules.into_iter().map(|m| m.name).collect(),
        _ => unreachable!(),
    };
    assert_eq!(
        archive,
        SANY_JAR_MODULES.iter().map(|m| m.to_string()).collect()
    );
    let corpus = crate::test_tools::tla_examples::specifications();
    let (mut roots, mut measured, mut missing, mut gaps, mut unparsed) = (0, 0, 0, 0, 0);
    let mut failures = Vec::new();
    for (root, case) in super::measured_roots::cases() {
        let path = match root.strip_prefix("corpus:") {
            Some(relative) => match &corpus {
                Some(folder) => folder.join(relative),
                None => continue,
            },
            None => super::measured_roots::fixtures().join(root),
        };
        roots += 1;
        let folder = path.parent().unwrap().to_path_buf();
        let graph = super::checked::CheckedGraph::seal_with(
            &path,
            ResolverProfile::import_with(folder, None),
        );
        gaps += usize::from(super::boundary::profile_gap(&graph));
        let first = super::boundary::errors(&graph).into_iter().next();
        if case.get("unparsed").is_some() {
            let cfg = path.with_extension("cfg");
            let refusal =
                crate::tla_input::import(&path, cfg.is_file().then_some(cfg.as_path())).err();
            let syntax = refusal
                .as_ref()
                .is_some_and(|r| r.kind == crate::tla_input::RefusalKind::Syntax);
            let message = first.as_ref().map(|(_, m)| m.as_str());
            match super::measured_roots::unparsed_fault(root, case, syntax, message) {
                Some(fault) => failures.push(fault),
                None => unparsed += 1,
            }
            continue;
        }
        let Some((_, message)) = first else {
            continue;
        };
        let text = message.split("\n(talia: ").next().unwrap().to_string();
        let held = case["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d["message"] == text.as_str());
        let absent = text
            .strip_prefix("Cannot find source file for module ")
            .and_then(|rest| rest.split(' ').next())
            .filter(|name| !SANY_JAR_MODULES.contains(name));
        if held {
            measured += 1;
        } else if absent.is_some() {
            missing += 1;
            eprintln!("DEFAULT-PROFILE-MISSING {root}: {text}");
        } else {
            failures.push(format!("{root}: {message}"));
        }
    }
    eprintln!(
        "DEFAULT PROFILE: roots={roots}, refused as TLC measured={measured}, refused for a module outside TLC's jar={missing}, profile gaps={gaps}, roots that TLC does not parse, refused in TLC's kind={unparsed}, faults={}",
        failures.len()
    );
    assert!(roots > 0);
    assert!(
        failures.is_empty(),
        "false refusals without TALIA_TLA_LIBRARY:\n{}",
        failures.join("\n")
    );
}
