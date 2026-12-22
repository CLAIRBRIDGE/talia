use super::*;
use std::collections::{BTreeMap, BTreeSet};

#[test]
fn measured_instance_boundaries_and_retained_inner() {
    let (s, g) = produce(&fixture("semantic/scope/r3/R.tla"));
    clean(&g);
    let sites: Vec<_> = g
        .instances
        .iter()
        .filter(|i| i.owner == s.root.unwrap())
        .collect();
    assert_eq!(sites.len(), 2);
    assert_eq!((sites[0].span.at.line, sites[0].span.at.col), (5, 1));
    assert_eq!((sites[1].span.at.line, sites[1].span.at.col), (6, 1));
    for site in &sites {
        assert_eq!(site.name.as_deref(), Some("I"));
        assert!(matches!(site.coverage, Coverage::RetainedGap(_)));
        assert!(!site.local);
    }
    assert_eq!(s.module(sites[0].target.unwrap()).name, "L");
    assert_eq!(s.module(sites[1].target.unwrap()).name, "M");
    assert!(g.context(sites[0].site).pending_instances.is_empty());
    assert_eq!(g.context(sites[1].site).pending_instances, [sites[0].id]);
    assert!(g.lookup(root(&s, &g).context, "I!Good").is_none());
    assert!(g.lookup(sites[0].site, "Inv").is_none());
    let measured = fs::read_to_string(fixture("semantic/scope/r3/expected.txt")).unwrap();
    let warnings: Vec<_> = measured
        .lines()
        .filter(|l| l.starts_with("Multiple declarations"))
        .map(str::trim_end)
        .collect();
    assert_eq!(
        warnings,
        [
            "Multiple declarations or definitions for symbol I!Good.",
            "Multiple declarations or definitions for symbol I."
        ]
    );
    for (site, expected) in sites.iter().zip([true, false]) {
        let target = g.module(site.target.unwrap()).unwrap();
        let good = g.lookup(target.context, "Good").unwrap();
        let body = g.symbol(good).body.unwrap();
        assert!(
            matches!(g.expressions[body.0].syntax.as_ref().map(|e| &e.kind),
            Some(crate::tla_input::ast::Kind::Bool(value)) if *value == expected)
        );
    }
    assert!(g.diagnostics.is_empty());
    assert!(measured.contains("Model checking completed. No error has been found."));
    let (s, g) = produce(&fixture("semantic/scope/n1/R.tla"));
    clean(&g);
    let a = kept(&s, &g, "a");
    assert_eq!(s.module(g.symbol(a).owner).name, "E");
    let mid = s.modules.iter().find(|m| m.name == "Mid").unwrap();
    let sites: Vec<_> = g.instances.iter().filter(|i| i.owner == mid.id).collect();
    assert_eq!(sites.len(), 2);
    assert!(sites[0].local);
    assert!(!sites[1].local);
    assert_eq!(s.module(sites[0].target.unwrap()).name, "B");
    assert_eq!(g.lookup(sites[0].site, "a"), Some(a));
    assert_eq!(g.lookup(sites[1].site, "a"), Some(a));
    assert!(matches!(
        g.expressions[g.symbol(a).body.unwrap().0]
            .syntax
            .as_ref()
            .map(|e| &e.kind),
        Some(crate::tla_input::ast::Kind::Num(0))
    ));
    let measured = fs::read_to_string(fixture("semantic/scope/n1/expected.txt")).unwrap();
    assert!(measured.contains("Multiple declarations or definitions for symbol a."));
    assert!(measured.contains("Model checking completed. No error has been found."));
    let (_, g) = produce(&fixture("ModNest.tla"));
    clean(&g);
    assert!(g.gaps.iter().any(|g| g.rule == ScopeRule::S12));
    assert_eq!(g.instances.len(), 1);
    let (_, g) = inline("---- MODULE Inner ----\nBad == Missing\n====\nInv == TRUE");
    clean(&g);
    assert!(!g.symbols.iter().any(|s| s.name == "Bad"));
}

#[test]
fn portable_scope_models_and_selector_views() {
    for name in ["InsertOrder", "FormalOrder", "LetOrder"] {
        let (_, g) = produce(&fixture(&format!("semantic/scope/{name}/{name}.tla")));
        clean(&g);
    }
    for (name, rule, message) in [
        ("DomainOrder", ScopeRule::S1, "Unknown operator: `i'."),
        (
            "RecursivePlacement",
            ScopeRule::S11,
            "A declaration may not appear within a recursive definition section.",
        ),
        (
            "LabelParams",
            ScopeRule::S13,
            "Label P must contain formal parameter `i'.",
        ),
        ("ForwardUse", ScopeRule::S1, "Unknown operator: `Later'."),
    ] {
        let (_, g) = produce(&fixture(&format!("semantic/scope/{name}/{name}.tla")));
        error(&g, rule, message);
    }
    for name in ["CenLabel", "SubExpr"] {
        let (s, g) = produce(&fixture(&format!("{name}.tla")));
        clean(&g);
        if name == "SubExpr" {
            let inv = kept(&s, &g, "Inv");
            assert!(g.expressions.iter().any(|e| matches!(e.occurrence,
                Some(OccurrenceBinding::SelectorView { base: id, .. }) if id == inv)));
            assert!(!g.symbols.iter().any(|s| s.name.contains('!')));
        }
    }
    let folder = Folder::new();
    folder.module("A", "THEOREM T == TRUE");
    let (s, g) = produce(&folder.module("R", "EXTENDS A\nView == T!:\nT == FALSE"));
    error(&g, ScopeRule::S4, "Operator T already defined or declared.");
    let t = kept(&s, &g, "T");
    assert!(g.expressions.iter().any(|e| matches!(e.occurrence,
        Some(OccurrenceBinding::SelectorView { base: id, .. }) if id == t)));
}

fn enumerate(folder: &Path, files: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(folder).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            enumerate(&path, files);
        } else if path.extension().is_some_and(|e| e == "tla") {
            files.push(path);
        }
    }
}

#[test]
fn known_gap_measured_precedence_conflicts() {
    use crate::tla_input::{
        ast::{DefBody, Kind, Unit},
        raw::RawSource,
    };
    let folder = Folder::new();
    let mut snapshots = Vec::new();
    for (name, body, message, definition) in [
        (
            "ExpressionCeilingsBad",
            "VARIABLE x\nId(p) == p\nK(p) == 0\nControl == K([]TRUE)\nBad == (x')'\nRng == [i \\in []TRUE |-> TRUE]\nBadK == K(UNCHANGED x')",
            "Precedence conflict between ops UNCHANGED in block line 8, col 22 to line 8, col 22 of module ExpressionCeilingsBad and '.",
            "BadK",
        ),
        (
            "ConstructorErrors",
            "VARIABLE x\nA == ENABLED []TRUE\nB == {[]TRUE}\nC == ([]TRUE = TRUE)\nD == [0 EXCEPT ![0] = []TRUE]\nE == [0 EXCEPT ![[]TRUE] = 0]\nF == CHOOSE i \\in []TRUE : TRUE\nG == [0 EXCEPT ![0][[]TRUE, 0] = 0]",
            "Precedence conflict between ops [] in block line 5, col 7 to line 5, col 8 of module ConstructorErrors and =.",
            "C",
        ),
    ] {
        let path = folder.module(name, body);
        snapshots.push((path, message, definition));
    }
    for (number, (path, message, definition)) in snapshots.into_iter().enumerate() {
        let source = SourceGraph::produce(&path, profile(&path));
        let scope = ScopeGraph::produce(&source);
        let complete = ScopeGraph::produce_instances(&source);
        let levels = super::super::levels::LevelGraph::produce_obligations(&source, &complete);
        let module = &source.module(source.root.unwrap()).name;
        let case = super::super::measured_diagnostics::cases()
            .iter()
            .find(|c| {
                c["test"] == "s23_p03_scope::fixtures::known_gap_measured_precedence_conflicts"
                    && c["case"] == number + 1
                    && c["module"] == *module
            })
            .unwrap();
        super::super::measured_diagnostics::assert_case(case, &source, &complete, Some(&levels));
        assert!(scope.diagnostics.is_empty(), "{:?}", scope.diagnostics);
        let text = fs::read_to_string(&path).unwrap();
        let raw = RawSource::parse(path.to_str().unwrap(), &text).unwrap();
        if definition == "C" {
            let error = raw.project().expect_err(message);
            assert!(
                error.to_string().contains("[] and = need parentheses"),
                "{message}\n{error}"
            );
            continue;
        }
        let projected = raw
            .project()
            .unwrap_or_else(|error| panic!("{message}\n{error}"));
        let def = projected
            .units
            .iter()
            .find_map(|unit| match unit {
                Unit::Def(def) if def.name == definition => Some(def),
                _ => None,
            })
            .unwrap();
        let DefBody::Expr(expr) = &def.body else {
            panic!("{message}")
        };
        assert!(
            matches!(&expr.kind, Kind::Name(_, args)
            if matches!(&args[0].kind, Kind::Unchanged(child)
                if matches!(child.kind, Kind::Prime(_)))),
            "{message}"
        );
    }
}

#[test]
fn every_fixture_module() {
    let base = fixture("");
    let mut files = Vec::new();
    enumerate(&base, &mut files);
    files.sort();
    assert!(files.len() >= 642);
    let mut cfgs = Vec::new();
    enumerate_cfgs(&base, &mut cfgs);
    cfgs.sort();
    let mut invocations: BTreeMap<PathBuf, Vec<PathBuf>> = BTreeMap::new();
    let mut external = BTreeSet::new();
    for cfg in cfgs {
        if cfg.starts_with(base.join("propfair")) {
            continue;
        }
        let stem = cfg.file_stem().unwrap().to_string_lossy();
        if stem.starts_with("FnPoint") {
            for module in files.iter().filter(|m| {
                m.parent() == cfg.parent()
                    && m.file_stem()
                        .unwrap()
                        .to_string_lossy()
                        .starts_with("FnPoint")
            }) {
                invocations
                    .entry(module.clone())
                    .or_default()
                    .push(cfg.clone());
            }
            continue;
        }
        if cfg == fixture("CfgView.cfg") {
            invocations
                .entry(fixture("CfgCons.tla"))
                .or_default()
                .push(cfg);
            continue;
        }
        if cfg.parent() == Some(base.join("fairguard").as_path()) && stem.starts_with("Prem") {
            invocations
                .entry(fixture("fairguard/FairPrem.tla"))
                .or_default()
                .push(cfg);
            continue;
        }
        if let Some(module) = files
            .iter()
            .filter(|m| {
                m.parent() == cfg.parent()
                    && stem.starts_with(m.file_stem().unwrap().to_string_lossy().as_ref())
            })
            .max_by_key(|m| m.file_stem().unwrap().len())
        {
            invocations.entry(module.clone()).or_default().push(cfg);
        } else {
            external.insert(cfg.strip_prefix(&base).unwrap().to_path_buf());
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
        .collect(),
        "Every other cfg must have an audited fixture module"
    );
    let mut faults = Vec::new();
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
        let graph = ScopeGraph::produce(&source);
        structural(&source, &graph);
        assert_eq!(
            graph.modules.len(),
            source.modules.len(),
            "{}: unfinished module",
            path.display()
        );
        if super::super::measured_roots::needs_absent_library(&source) {
            continue;
        }
        let found: Vec<_> = graph
            .errors()
            .map(|d| super::super::measured_diagnostics::diagnostic(&source, d))
            .collect();
        checked += 1;
        faults.extend(super::super::measured_roots::unmeasured(path, &found));
    }
    assert!(checked > 0, "fixture audit must check modules");
    assert!(
        faults.is_empty(),
        "Scope errors that TLC's parser does not give, or unmeasured modules:\n{}",
        faults.join("\n")
    );
}

fn enumerate_cfgs(folder: &Path, files: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(folder).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            enumerate_cfgs(&path, files);
        } else if path.extension().is_some_and(|e| e == "cfg") {
            files.push(path);
        }
    }
}

fn structural(source: &SourceGraph, g: &ScopeGraph) {
    for (i, c) in g.contexts.iter().enumerate() {
        assert_eq!(c.id.0, i);
        assert!(c.parent.is_none_or(|parent| parent.0 < i));
        let mut names = BTreeSet::new();
        for (name, symbol) in &c.entries {
            assert!(names.insert(super::super::syntax::canonical(name)));
            assert!(symbol.0 < g.symbols.len());
        }
    }
    for (i, s) in g.symbols.iter().enumerate() {
        assert_eq!(s.id.0, i);
        assert!(s.scope.0 < g.contexts.len());
        assert!(s.body.is_none_or(|id| id.0 < g.expressions.len()));
        assert!(s.formals.iter().all(|id| id.0 < g.symbols.len()));
        source.module(s.owner);
    }
    for (i, e) in g.expressions.iter().enumerate() {
        assert_eq!(e.id.0, i);
        assert!(e.children.iter().all(|id| id.0 < g.expressions.len()));
        assert!(e.binders.iter().all(|id| id.0 < g.symbols.len()));
        let raw = &source.module(e.written_module).raw;
        assert!(e.span.bytes.start <= e.span.bytes.end && e.span.bytes.end <= raw.text.len());
        assert!(
            raw.text.is_char_boundary(e.span.bytes.start)
                && raw.text.is_char_boundary(e.span.bytes.end)
        );
    }
    for (i, instance) in g.instances.iter().enumerate() {
        assert_eq!(instance.id.0, i);
        assert!(instance.site.0 < g.contexts.len());
        assert!(matches!(instance.coverage, Coverage::RetainedGap(_)));
    }
}
