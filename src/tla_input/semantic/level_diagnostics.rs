use super::{
    graph::ScopeGraph,
    levels::LevelGraph,
    source::{EdgeResolution, ModuleId, SourceGraph},
};
use std::collections::BTreeSet;

fn dependencies(
    source: &SourceGraph,
    id: ModuleId,
    seen: &mut BTreeSet<ModuleId>,
    order: &mut Vec<ModuleId>,
) {
    if !seen.insert(id) {
        return;
    }
    for edge in source.edges.iter().filter(|e| e.owner == id) {
        if let EdgeResolution::Module(target) = edge.resolution {
            crate::stack::maybe_grow(|| dependencies(source, target, seen, order));
        }
    }
    order.push(id);
}

impl LevelGraph {
    pub(super) fn gate_diagnostics(&mut self, source: &SourceGraph, scope: &ScopeGraph) {
        let mut order = Vec::new();
        if let Some(root) = source.root {
            dependencies(source, root, &mut BTreeSet::new(), &mut order);
        }
        let mut allowed = BTreeSet::new();
        if source.diagnostics.is_empty() {
            for module in order {
                let file = source.module(module).raw.file.as_str();
                if scope.errors().any(|d| d.span.at.file.as_ref() == file) {
                    break;
                }
                allowed.insert(module);
                if self
                    .diagnostics
                    .iter()
                    .any(|d| d.span.at.file.as_ref() == file)
                {
                    break;
                }
            }
        }
        self.diagnostics.retain(|d| {
            source
                .modules
                .iter()
                .any(|m| allowed.contains(&m.id) && m.raw.file.as_str() == d.span.at.file.as_ref())
        });
    }
}
