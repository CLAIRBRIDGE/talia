use super::super::lower::children_of;
use super::super::tla;
use super::{Before, Entry};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug)]
pub(crate) struct Snapshot {
    nodes: Vec<tla::Node>,
    symbols: Vec<tla::Symbol>,
    definitions: Vec<(
        tla::Id,
        Vec<crate::backend::core::SymbolId>,
        crate::backend::core::SymbolId,
    )>,
}

impl Snapshot {
    pub(crate) fn of(module: &tla::Module) -> Self {
        Self {
            nodes: module.expressions.clone(),
            symbols: module.symbols.clone(),
            definitions: module
                .definitions
                .iter()
                .map(|definition| {
                    (
                        definition.value,
                        definition.parameters.clone(),
                        definition.name,
                    )
                })
                .collect(),
        }
    }

    pub(crate) fn kind(&self, id: usize) -> Option<&tla::Kind> {
        self.nodes.get(id).map(|node| &node.kind)
    }

    pub(crate) fn text(&self, id: usize) -> String {
        super::text::text_in(&self.nodes, &self.symbols, tla::Id(id))
    }
}

fn shape(kind: &tla::Kind) -> (tla::Kind, Vec<usize>) {
    let mut kind = kind.clone();
    let mut children = vec![];
    children_of(&mut kind, |child| {
        children.push(child.0);
        *child = tla::Id(0);
    });
    (kind, children)
}

struct Explain<'a> {
    input: &'a [tla::Node],
    output: &'a [tla::Node],
    symbols: (&'a [tla::Symbol], &'a [tla::Symbol]),
    entries: &'a [Entry],
    by_after: HashMap<usize, Vec<usize>>,
    memo: HashMap<(usize, usize), bool>,
    active: HashSet<(usize, usize)>,
}

impl Explain<'_> {
    fn explain(&mut self, i: usize, o: usize) -> bool {
        if let Some(found) = self.memo.get(&(i, o)) {
            return *found;
        }
        if !self.active.insert((i, o)) {
            return false;
        }
        let found = crate::stack::maybe_grow(|| self.same_shape(i, o) || self.by_entry(i, o));
        self.active.remove(&(i, o));
        self.memo.insert((i, o), found);
        found
    }

    fn shapes(&self, i: usize, o: usize) -> Option<(Vec<usize>, Vec<usize>)> {
        let (left, ins) = shape(&self.input.get(i)?.kind);
        let (right, outs) = shape(&self.output.get(o)?.kind);
        (left == right && ins.len() == outs.len()).then_some((ins, outs))
    }

    fn same_shape(&mut self, i: usize, o: usize) -> bool {
        let Some((ins, outs)) = self.shapes(i, o) else {
            return false;
        };
        ins.into_iter()
            .zip(outs)
            .all(|(child, other)| self.explain(child, other))
    }

    fn by_entry(&mut self, i: usize, o: usize) -> bool {
        let Some(made) = self.by_after.get(&o).cloned() else {
            return false;
        };
        made.into_iter().any(|index| {
            let entry = &self.entries[index];
            let parts = entry.parts.clone();
            let before = match entry.before {
                Some(Before::Input(before)) => before == i,
                Some(Before::Output(before)) => before != o && self.explain(i, before),
                None => false,
            };
            before && parts.into_iter().all(|(p, q)| self.explain(p, q))
        })
    }

    fn first_gap(&mut self, i: usize, o: usize, depth: usize) -> String {
        if depth > 0
            && let Some((ins, outs)) = self.shapes(i, o)
            && let Some((child, other)) = ins
                .into_iter()
                .zip(outs)
                .find(|(child, other)| !self.explain(*child, *other))
        {
            return self.first_gap(child, other, depth - 1);
        }
        let before = super::text::text_in(self.input, self.symbols.0, tla::Id(i));
        let after = super::text::text_in(self.output, self.symbols.1, tla::Id(o));
        format!("input node {i} {before} -> output node {o} {after}")
    }
}

pub(super) fn check(
    snapshot: &Snapshot,
    module: &tla::Module,
    entries: &[Entry],
    root: Option<(usize, usize)>,
) -> (usize, Vec<String>) {
    let mut by_after = HashMap::<usize, Vec<usize>>::new();
    for (index, entry) in entries.iter().enumerate() {
        if let Some(after) = entry.after {
            by_after.entry(after).or_default().push(index);
        }
    }
    let mut explain = Explain {
        input: &snapshot.nodes,
        output: &module.expressions,
        symbols: (&snapshot.symbols, &module.symbols),
        entries,
        by_after,
        memo: HashMap::new(),
        active: HashSet::new(),
    };
    if let Some((before, after)) = root {
        if explain.explain(before, after) {
            return (1, vec![]);
        }
        return (
            1,
            vec![format!("value: {}", explain.first_gap(before, after, 512))],
        );
    }
    let old = snapshot
        .definitions
        .iter()
        .map(|(value, parameters, name)| (*name, (*value, parameters)))
        .collect::<HashMap<_, _>>();
    let name =
        |symbol: crate::backend::core::SymbolId| module.symbols[symbol.0].generated_name.clone();
    let mut unexplained = vec![];
    for definition in &module.definitions {
        let value = definition.value.0;
        match old.get(&definition.name) {
            Some((before, parameters)) => {
                if **parameters != definition.parameters {
                    unexplained.push(format!("{}: parameters changed", name(definition.name)));
                } else if !explain.explain(before.0, value) {
                    let gap = explain.first_gap(before.0, value, 512);
                    unexplained.push(format!("{}: {gap}", name(definition.name)));
                }
            }
            None => {
                let made = entries.iter().any(|entry| {
                    entry.after == Some(value)
                        && matches!(entry.before, Some(Before::Input(before))
                            if explain.same_shape(before, value))
                });
                if !made {
                    unexplained.push(format!(
                        "{}: new definition with no entry",
                        name(definition.name)
                    ));
                }
            }
        }
    }
    let kept = module
        .definitions
        .iter()
        .map(|definition| definition.name)
        .collect::<HashSet<_>>();
    for (_, _, symbol) in &snapshot.definitions {
        if !kept.contains(symbol) {
            unexplained.push(format!("{}: definition removed", name(*symbol)));
        }
    }
    (module.definitions.len(), unexplained)
}

pub(crate) fn same_tree(nodes: &[tla::Node], a: usize, b: usize) -> bool {
    let mut pending = vec![(a, b)];
    let mut seen = HashSet::new();
    while let Some((a, b)) = pending.pop() {
        if a == b || !seen.insert((a, b)) {
            continue;
        }
        let (left, ins) = shape(&nodes[a].kind);
        let (right, outs) = shape(&nodes[b].kind);
        if left != right || ins.len() != outs.len() {
            return false;
        }
        pending.extend(ins.into_iter().zip(outs));
    }
    true
}
