use super::*;
use crate::tla_input::{Refusal, raw::RawUnitKind};

fn enumerate(folder: &Path, out: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(folder).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() {
            enumerate(&path, out);
        } else if path.extension().is_some_and(|e| e == "tla") {
            out.push(path);
        }
    }
}

fn boundary(
    graph: &SourceGraph,
    target: ModuleId,
    standards: &BTreeSet<String>,
    active: &mut BTreeSet<ModuleId>,
) -> Option<String> {
    if !active.insert(target) {
        return None;
    }
    for edge in &graph.edges {
        if edge.resolution != EdgeResolution::Module(target) {
            continue;
        }
        let owner = graph.module(edge.owner);
        if standards.contains(&owner.name) {
            return Some(format!(
                "M2/M3: old standard table {} has no text dependency walk",
                owner.name
            ));
        }
        let block = &owner.raw.modules[0];
        for unit in &block.units {
            if !unit.span.bytes.contains(&edge.span.bytes.start) {
                continue;
            }
            match &unit.kind {
                RawUnitKind::Definition(def) => {
                    let tokens: Vec<_> = owner.raw.tokens[def.body.tokens.clone()]
                        .iter()
                        .filter(|t| t.token.comment().is_none())
                        .collect();
                    if tokens.first().is_some_and(|t| t.token.is_word("INSTANCE"))
                        && crate::tla_input::load::is_standard(&edge.name)
                    {
                        return Some(format!(
                            "M2/M3: old named standard INSTANCE in {} bypasses source records",
                            owner.name
                        ));
                    }
                    if !def.params.is_empty()
                        && tokens.first().is_some_and(|t| t.token.is_word("INSTANCE"))
                    {
                        return Some(format!(
                            "M2: old loader skips parameterized INSTANCE {} in {}",
                            def.name.text, owner.name
                        ));
                    }
                    if tokens.iter().any(|t| t.token.is_word("LET")) {
                        return Some(format!(
                            "M2: old LET/WITH dependency loading can defer a failed instance in {}",
                            owner.name
                        ));
                    }
                }
                RawUnitKind::Assumption(_) | RawUnitKind::Theorem(_) => {
                    return Some(format!(
                        "M2: old loader does not lift statement dependencies in {}",
                        owner.name
                    ));
                }
                _ => {}
            }
        }
        if let Some(reason) = boundary(graph, edge.owner, standards, active) {
            return Some(reason);
        }
    }
    active.remove(&target);
    None
}

fn stopped(complete: bool, refusal: Option<&Refusal>) -> Option<String> {
    if complete {
        return None;
    }
    refusal.map(|r| {
        format!(
            "M2: old loader stopped before completing source discovery: {:?} at {}: {}",
            r.kind, r.place, r.message
        )
    })
}

#[test]
fn every_fixture_module_selection() {
    let temp = Folder::new();
    let cfg = temp.write("source-only.cfg", "");
    let root = fixture("");
    let mut files = Vec::new();
    enumerate(&root, &mut files);
    files.sort();
    assert!(
        files.len() >= 629,
        "fixture enumeration lost the supplied inventory"
    );
    let mut reports = Vec::new();
    let mut unexplained = Vec::new();
    let mut equal = 0;
    for file in &files {
        let mut p = profile(file.parent().unwrap(), ResolverKind::RetainedPinned);
        if let Some(library) = crate::tla_input::sources::library_folder() {
            p.libraries.insert(0, SourceEntry::Directory(library));
            for overlay in &mut p.overlays {
                overlay.library_index += 1;
            }
        }
        let graph = SourceGraph::produce(file, p);
        let (observation, result) = super::super::observe::capture(file, &cfg);
        let old = if let Ok(model) = &result {
            assert!(
                model
                    .sources
                    .keys()
                    .all(|name| observation.modules.contains(name)),
                "{}",
                file.display()
            );
            assert!(
                model.standard.is_subset(&observation.standards),
                "{}",
                file.display()
            );
            model
                .sources
                .keys()
                .cloned()
                .chain(model.standard.iter().cloned())
                .collect()
        } else {
            observation
                .modules
                .union(&observation.standards)
                .cloned()
                .collect::<BTreeSet<_>>()
        };
        let new = names(&graph);
        let label = file.strip_prefix(&root).unwrap().display().to_string();
        if old == new {
            assert_eq!(old, new, "{label}");
            equal += 1;
            reports.push(format!("EQUAL {label}: {new:?}"));
            continue;
        }
        let refusal = result.as_ref().err();
        let mut reasons = Vec::new();
        let mut reconciled_old = old.clone();
        let mut reconciled_new = new.clone();
        for name in new.difference(&old) {
            let reason = boundary(
                &graph,
                named(&graph, name).id,
                &observation.standards,
                &mut BTreeSet::new(),
            )
            .or_else(|| stopped(observation.discovery_complete, refusal));
            match reason {
                Some(reason) => {
                    reasons.push(format!("+{name}: {reason}"));
                    reconciled_new.remove(name);
                }
                None => unexplained.push(format!("{label}: unexplained graph-only {name}")),
            }
        }
        for name in old.difference(&new) {
            let mismatch = graph.diagnostics.iter().find(|d| {
                d.rule == SourceRule::M4
                    && d.message.starts_with("File name '")
                    && observation
                        .files
                        .get(name)
                        .is_some_and(|files| files.contains(d.span.at.file.as_ref()))
            });
            let inner = graph
                .edges
                .iter()
                .find(|e| e.name == *name && e.resolution == EdgeResolution::RetainedInner);
            let reason = if let Some(d) = mismatch {
                Some(format!("M4: external header validation: {}", d.message))
            } else if inner.is_some() {
                Some("M1: old file-first lookup versus retained inner context boundary".into())
            } else if observation.standards.contains(name)
                && graph
                    .edges
                    .iter()
                    .any(|e| e.name == *name && e.resolution == EdgeResolution::Missing)
            {
                Some(format!(
                    "M3/M7: old standard table {name} has no selected source in this explicit profile"
                ))
            } else {
                None
            };
            match reason {
                Some(reason) => {
                    reasons.push(format!("-{name}: {reason}"));
                    reconciled_old.remove(name);
                }
                None => unexplained.push(format!("{label}: unexplained old-only {name}")),
            }
        }
        if reconciled_old != reconciled_new {
            unexplained.push(format!(
                "{label}: residual source sets differ: {reconciled_old:?} != {reconciled_new:?}"
            ));
        }
        reports.push(format!(
            "DIFFERENCE {label}\n  old={old:?}\n  graph={new:?}\n  {}",
            reasons.join("\n  ")
        ));
    }
    eprintln!("{}", reports.join("\n"));
    assert!(equal > 0, "the comparison must include equal closures");
    assert!(
        unexplained.is_empty(),
        "{}\n{}",
        unexplained.join("\n"),
        reports.join("\n")
    );
    assert_eq!(reports.len(), files.len());
}
