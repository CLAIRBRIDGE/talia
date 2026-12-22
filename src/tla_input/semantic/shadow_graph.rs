use super::{
    checked::CheckedGraph,
    graph::*,
    shadow::{ACTUAL, Class, Key, OUTSIDE, file_name, show},
    source::ModuleId,
};
use crate::tla_input::{
    Place,
    ast::{Expr, Kind},
};
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub(super) struct Columns {
    file: String,
    lines: Vec<usize>,
    text: String,
    by_place: HashMap<(usize, usize), usize>,
}

impl Columns {
    pub(super) fn new(raw: &crate::tla_input::raw::RawSource) -> Self {
        let mut lines = vec![0];
        lines.extend(
            raw.text
                .bytes()
                .enumerate()
                .filter(|(_, b)| *b == b'\n')
                .map(|(i, _)| i + 1),
        );
        Self {
            file: file_name(&raw.file),
            lines,
            text: raw.text.clone(),
            by_place: raw
                .tokens
                .iter()
                .map(|t| ((t.span.at.line, t.span.at.col), t.span.bytes.start))
                .collect(),
        }
    }
    pub(super) fn byte_key(&self, byte: usize) -> Key {
        let line = self.lines.partition_point(|start| *start <= byte);
        let start = self.lines[line - 1];
        let col = self.text[start..byte].chars().count() + 1;
        (self.file.clone(), line, col)
    }
    pub(super) fn place_key(&self, place: &Place) -> Option<Key> {
        let byte = self.by_place.get(&(place.line, place.col))?;
        Some(self.byte_key(*byte))
    }
}

pub(super) struct Pass<'g> {
    pub(super) g: &'g CheckedGraph,
    pub(super) columns: BTreeMap<ModuleId, Columns>,
    pub(super) root_closure: BTreeSet<ModuleId>,
    pub(super) tokens: HashMap<Key, String>,
    pub(super) bytes: HashMap<Key, (ModuleId, usize)>,
}

impl<'g> Pass<'g> {
    pub(super) fn new(g: &'g CheckedGraph) -> Self {
        let columns: BTreeMap<ModuleId, Columns> = g
            .source
            .modules
            .iter()
            .map(|m| (m.id, Columns::new(&m.raw)))
            .collect();
        let mut root_closure = BTreeSet::new();
        let mut work: Vec<ModuleId> = g.source.root.into_iter().collect();
        while let Some(m) = work.pop() {
            if root_closure.insert(m) {
                for e in &g.source.edges {
                    if e.owner == m
                        && e.kind == super::source::DependencyKind::Extends
                        && let super::source::EdgeResolution::Module(id) = e.resolution
                    {
                        work.push(id);
                    }
                }
            }
        }
        let mut tokens = HashMap::new();
        let mut bytes = HashMap::new();
        for m in &g.source.modules {
            let columns = &columns[&m.id];
            for t in m.raw.tokens.iter().filter(|t| t.token.comment().is_none()) {
                let key = columns.byte_key(t.span.bytes.start);
                bytes.insert(key.clone(), (m.id, t.span.bytes.start));
                tokens.insert(key, m.raw.text[t.span.bytes.clone()].to_string());
            }
        }
        Self {
            g,
            columns,
            root_closure,
            tokens,
            bytes,
        }
    }

    pub(super) fn gap_at(&self, key: &Key) -> Option<String> {
        let (module, byte) = self.bytes.get(key)?;
        let file = &self.g.source.module(*module).raw.file;
        let inside = |span: &crate::tla_input::raw::SourceSpan| {
            *span.at.file == **file && span.bytes.contains(byte)
        };
        self.g
            .scope
            .gaps
            .iter()
            .find(|gap| inside(&gap.span))
            .map(|gap| format!("{:?} retained gap: {}", gap.rule, gap.reason))
            .or_else(|| {
                self.g
                    .source
                    .gaps
                    .iter()
                    .find(|gap| inside(&gap.span))
                    .map(|gap| format!("{:?} retained gap: {}", gap.rule, gap.reason))
            })
    }

    pub(super) fn definition_key(&self, symbol: &SymbolRecord) -> String {
        let Some(module) = self
            .g
            .source
            .modules
            .iter()
            .find(|m| m.source == symbol.original.source)
        else {
            return format!("{} (no source)", symbol.name);
        };
        let start = symbol.original.span.bytes.start;
        let token = module.raw.tokens.iter().find(|t| {
            t.span.bytes.start >= start && t.token.comment().is_none() && !t.token.is_word("LOCAL")
        });
        match token {
            Some(t) => show(&self.columns[&module.id].byte_key(t.span.bytes.start)),
            None => format!("{} (no token)", symbol.name),
        }
    }

    pub(super) fn original(&self, mut id: SymbolId) -> SymbolId {
        for _ in 0..16 {
            match self.g.scope.instance_copies.iter().find(|c| c.copy == id) {
                Some(c) => id = c.source,
                None => break,
            }
        }
        id
    }

    pub(super) fn expression_key(&self, id: ExprId) -> Option<Key> {
        let e = &self.g.scope.expressions[id.0];
        let at = e.syntax.as_ref().map_or(&e.span.at, ordinary_at);
        self.columns[&e.written_module].place_key(at)
    }

    pub(super) fn symbol_ids(&self, id: SymbolId, depth: usize) -> BTreeSet<String> {
        let scope = &self.g.scope;
        let id = self.original(id);
        let symbol = scope.symbol(id);
        let module = &self.g.source.module(symbol.owner).name;
        if crate::tla_input::load::is_standard(module) {
            return BTreeSet::from([OUTSIDE.into()]);
        }
        match symbol.kind {
            SymbolKind::Formal | SymbolKind::Bound => {
                let mut out = BTreeSet::from(["bound".into(), format!("local {}", symbol.name)]);
                out.extend(
                    scope
                        .symbols
                        .iter()
                        .filter(|o| {
                            o.kind == SymbolKind::Operator
                                && o.function_parameters.is_some()
                                && o.owner == symbol.owner
                                && o.name == symbol.name
                                && o.original.span.bytes == symbol.original.span.bytes
                        })
                        .map(|o| self.definition_key(o)),
                );
                out
            }
            SymbolKind::Operator | SymbolKind::Instance => {
                let mut out = BTreeSet::from([self.definition_key(symbol)]);
                let module_level = scope
                    .module(symbol.owner)
                    .is_some_and(|m| m.context == symbol.scope);
                if !module_level {
                    out.insert(format!("local {}", symbol.name));
                }
                out
            }
            SymbolKind::Statement => {
                let expression = scope
                    .statements
                    .iter()
                    .find(|s| s.symbol == Some(id))
                    .and_then(|s| s.expression)
                    .and_then(|e| self.expression_key(e));
                BTreeSet::from([expression
                    .map(|k| show(&k))
                    .unwrap_or_else(|| self.definition_key(symbol))])
            }
            SymbolKind::Constant | SymbolKind::Variable => {
                let mut out = BTreeSet::new();
                let mut formal = false;
                for instance in &scope.checked_instances {
                    if !instance.actuals.iter().any(|a| a.declaration == id) {
                        continue;
                    }
                    formal = true;
                    let mut actuals = instance.actuals.iter().filter(|a| a.declaration == id);
                    let all: Vec<&Actual> = actuals.by_ref().collect();
                    let actual = all
                        .iter()
                        .find(|a| a.origin == ActualOrigin::Explicit)
                        .or(all.first());
                    match actual {
                        Some(a) if depth < 8 => out.extend(self.actual_ids(a, depth + 1)),
                        Some(_) => {
                            out.insert("actual chain deeper than 8".into());
                        }
                        None => {
                            out.insert("missing".into());
                        }
                    }
                }
                if !formal || self.root_closure.contains(&symbol.owner) {
                    out.insert(self.definition_key(symbol));
                }
                out
            }
        }
    }

    pub(super) fn actual_ids(&self, actual: &Actual, depth: usize) -> BTreeSet<String> {
        match (actual.origin, actual.value) {
            (ActualOrigin::Explicit, ActualValue::Expression(e)) => {
                let e = &self.g.scope.expressions[e.0];
                match (&e.syntax, &e.occurrence) {
                    (
                        Some(Expr {
                            kind: Kind::Name(_, args),
                            ..
                        }),
                        Some(OccurrenceBinding::Bound(callee)),
                    ) if args.is_empty() => self.callee_ids(*callee, depth),
                    _ => BTreeSet::from([ACTUAL.into()]),
                }
            }
            (_, ActualValue::Operator(callee)) => self.callee_ids(callee, depth),
            (ActualOrigin::Default, ActualValue::Expression(e)) => {
                match &self.g.scope.expressions[e.0].occurrence {
                    Some(OccurrenceBinding::Bound(callee)) => self.callee_ids(*callee, depth),
                    _ => BTreeSet::from(["missing".into()]),
                }
            }
            (_, ActualValue::Lambda(_)) => BTreeSet::from([ACTUAL.into()]),
            (_, ActualValue::Unresolved(_)) => BTreeSet::from(["missing".into()]),
        }
    }

    pub(super) fn callee_ids(&self, callee: ResolvedCallee, depth: usize) -> BTreeSet<String> {
        match callee {
            ResolvedCallee::Language(_) => BTreeSet::from([OUTSIDE.into()]),
            ResolvedCallee::Source(s) => self.symbol_ids(s, depth),
        }
    }

    pub(super) fn occurrence_ids(&self, e: &ResolvedExpr) -> BTreeSet<String> {
        match &e.occurrence {
            Some(OccurrenceBinding::Bound(callee)) => self.callee_ids(*callee, 0),
            Some(OccurrenceBinding::PendingInstances(_)) => BTreeSet::from(["pending".into()]),
            Some(OccurrenceBinding::Missing) => BTreeSet::from(["missing".into()]),
            Some(OccurrenceBinding::SelectorView { selected, .. }) => BTreeSet::from([self
                .expression_key(*selected)
                .map_or("selector".into(), |k| show(&k))]),
            Some(OccurrenceBinding::RetainedSelector { .. }) => {
                BTreeSet::from(["retained selector".into()])
            }
            None => BTreeSet::from(["no binding".into()]),
        }
    }

    pub(super) fn definition_keys(&self) -> BTreeSet<String> {
        self.g
            .scope
            .symbols
            .iter()
            .filter(|s| !matches!(s.kind, SymbolKind::Formal | SymbolKind::Bound))
            .flat_map(|s| {
                let mut keys = vec![self.definition_key(s)];
                if s.kind == SymbolKind::Statement {
                    keys.extend(self.symbol_ids(s.id, 8));
                }
                keys
            })
            .collect()
    }

    pub(super) fn index(&self) -> HashMap<(Key, Class), Vec<(String, BTreeSet<String>)>> {
        let mut out: HashMap<(Key, Class), Vec<(String, BTreeSet<String>)>> = HashMap::new();
        for e in &self.g.scope.expressions {
            let Some(syntax) = &e.syntax else { continue };
            let through;
            let (class, spelling) = match &syntax.kind {
                Kind::Name(n, _) | Kind::OpArg(n) => (Class::Name, n),
                Kind::Unary(n, _) | Kind::Binary(n, _, _) => (Class::Operator, n),
                Kind::Through(path, _) => {
                    through = crate::tla_input::inst_param::plain_path(path);
                    (Class::Name, &through)
                }
                _ => continue,
            };
            let Some(key) = self.columns[&e.written_module].place_key(&syntax.at) else {
                continue;
            };
            out.entry((key, class))
                .or_default()
                .push((spelling.clone(), self.occurrence_ids(e)));
        }
        out
    }
}

pub(super) fn ordinary_at(e: &Expr) -> &Place {
    match &e.kind {
        Kind::Binary(op, left, _) if op == "/\\" || op == "\\/" => ordinary_at(left),
        _ => &e.at,
    }
}
