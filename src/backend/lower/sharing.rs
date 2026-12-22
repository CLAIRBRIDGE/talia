use super::*;
use crate::backend::rewrites::Before;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn children(kind: &mut tla::Kind, mut visit: impl FnMut(&mut TlaId)) {
    use tla::Kind::*;
    match kind {
        Literal(_) | Name(_) | Builtin(_) | Prime(_) => {}
        After(v) | Unary(_, v) | Enabled(v) | Field(v, _) => visit(v),
        Binary(_, a, b) | Index(a, b) => {
            visit(a);
            visit(b);
        }
        And(v) | Or(v) | Tuple(v) | Set(v) => v.iter_mut().for_each(visit),
        Record(fields) | RecordSet(fields) => fields.iter_mut().for_each(|(_, v)| visit(v)),
        FunctionLiteral(entries) => entries.iter_mut().for_each(|(k, v)| {
            visit(k);
            visit(v);
        }),
        FunctionSet { domain, range } => {
            visit(domain);
            visit(range);
        }
        Lambda { body, .. } => visit(body),
        Except { source, fields } => {
            visit(source);
            fields.iter_mut().for_each(|(_, v)| visit(v));
        }
        FunctionExcept { source, entries } => {
            visit(source);
            for (keys, value) in entries {
                keys.iter_mut().for_each(&mut visit);
                visit(value);
            }
        }
        Call(f, args) => {
            visit(f);
            args.iter_mut().for_each(visit);
        }
        If { condition, yes, no } => {
            visit(condition);
            visit(yes);
            visit(no);
        }
        Map { binders, value } | SetMapCartesian { binders, value } => {
            binders.iter_mut().for_each(|(_, d)| visit(d));
            visit(value);
        }
        SetFilter {
            domain, predicate, ..
        }
        | Choose {
            domain, predicate, ..
        } => {
            visit(domain);
            visit(predicate);
        }
        SetMap {
            binders,
            value,
            predicate,
        } => {
            binders.iter_mut().for_each(|(_, d)| visit(d));
            visit(value);
            if let Some(p) = predicate {
                visit(p);
            }
        }
        Quant { domain, value, .. } => {
            visit(domain);
            visit(value);
        }
        Case(arms) => {
            for (condition, value) in arms {
                if let Some(c) = condition {
                    visit(c);
                }
                visit(value);
            }
        }
        Let { bindings, value } => {
            bindings.iter_mut().for_each(|(_, v)| visit(v));
            visit(value);
        }
        LetOperator { body, value, .. } => {
            visit(body);
            visit(value);
        }
        LetFunction {
            domain,
            body,
            value,
            ..
        } => {
            visit(domain);
            visit(body);
            visit(value);
        }
        Stutter { action, frame }
        | TemporalStep { action, frame, .. }
        | Fairness { action, frame, .. } => {
            visit(action);
            visit(frame);
        }
    }
}

pub(super) fn bound(kind: &tla::Kind) -> Vec<SymbolId> {
    use tla::Kind::*;
    match kind {
        Lambda { parameters, .. } => parameters.clone(),
        Map { binders, .. } | SetMap { binders, .. } | SetMapCartesian { binders, .. } => {
            binders.iter().map(|(s, _)| *s).collect()
        }
        Quant { binder, .. } | SetFilter { binder, .. } | Choose { binder, .. } => vec![*binder],
        Let { bindings, .. } => bindings.iter().map(|(s, _)| *s).collect(),
        LetOperator {
            name, parameters, ..
        } => std::iter::once(*name)
            .chain(parameters.iter().copied())
            .collect(),
        LetFunction { name, binder, .. } => vec![*name, *binder],
        _ => vec![],
    }
}

impl Lowering<'_> {
    fn shareable_values(&self) -> Vec<(TlaId, ValueType)> {
        let mut values = self
            .expressions
            .iter()
            .enumerate()
            .filter_map(|(index, target)| {
                let source = self.source.expression(CoreExprId(index));
                (source.effect.base <= source::Level::State
                    && !matches!(source.ty, ValueType::Function(..)))
                .then(|| target.map(|id| (id, source.ty.clone())))
                .flatten()
            })
            .collect::<Vec<_>>();
        let mut types = values
            .iter()
            .map(|(id, ty)| (id.0, ty.clone()))
            .collect::<BTreeMap<_, _>>();
        for (old, new) in &self.inlined_copies {
            if let Some(ty) = types.get(&old.0).cloned() {
                types.insert(new.0, ty.clone());
                values.push((*new, ty));
            }
        }
        values
    }

    pub(super) fn share_values(&mut self) {
        if self.apalache {
            return;
        }
        self.begin_pass("coalesce");
        keys::coalesce(self);
        self.end_pass();
        self.begin_pass("let-share");
        let mut candidates = self
            .shareable_values()
            .into_iter()
            .map(|(id, ty)| (id.0, ty))
            .collect::<BTreeMap<_, _>>();
        let temporal_definitions = self
            .source
            .definitions
            .iter()
            .filter_map(|definition| {
                let expression = match definition.kind {
                    source::DefinitionKind::Value(e)
                    | source::DefinitionKind::Assume(e)
                    | source::DefinitionKind::Reach(e) => e,
                    source::DefinitionKind::Function { body, .. } => body,
                    _ => return None,
                };
                (self.source.expression(expression).effect.base == source::Level::Temporal)
                    .then_some(definition.symbol)
            })
            .collect::<BTreeSet<_>>();
        let count = self.module.expressions.len();
        let mut edges = Vec::with_capacity(count);
        let mut free: Vec<BTreeSet<SymbolId>> = Vec::with_capacity(count);
        for index in 0..count {
            let mut kind = self.module.expressions[index].kind.clone();
            let mut ids = vec![];
            children(&mut kind, |id| ids.push(id.0));
            let mut names = BTreeSet::new();
            if let tla::Kind::Name(s) | tla::Kind::Prime(s) = kind {
                names.insert(s);
            }
            for child in &ids {
                names.extend(free[*child].iter().copied());
            }
            for binder in bound(&kind) {
                names.remove(&binder);
            }
            free.push(names);
            edges.push(ids);
        }
        let mut shared_roots = vec![];
        for definition in 0..self.module.definitions.len() {
            if temporal_definitions.contains(&self.module.definitions[definition].name) {
                continue;
            }
            let root = self.module.definitions[definition].value.0;
            let mut reachable = BTreeSet::new();
            let mut contexts = BTreeSet::new();
            let mut under_binder = BTreeSet::new();
            let mut uses = BTreeMap::<usize, usize>::new();
            let mut locals = BTreeSet::new();
            let mut temporal = false;
            let mut pending = vec![(root, false)];
            while let Some((id, inside)) = pending.pop() {
                if !contexts.insert((id, inside)) {
                    continue;
                }
                let first = reachable.insert(id);
                temporal |= matches!(
                    self.module.expressions[id].kind,
                    tla::Kind::Unary(tla::Unary::Always | tla::Unary::Eventually, _)
                        | tla::Kind::TemporalStep { .. }
                        | tla::Kind::Fairness { .. }
                );
                let bound = bound(&self.module.expressions[id].kind);
                let nested = inside || !bound.is_empty();
                locals.extend(bound);
                if inside {
                    under_binder.insert(id);
                }
                for child in &edges[id] {
                    if first {
                        *uses.entry(*child).or_default() += 1;
                    }
                    pending.push((*child, nested));
                }
            }
            if temporal {
                continue;
            }
            shared_roots.push(definition);
            let selected = uses
                .iter()
                .filter_map(|(id, uses)| {
                    let invariant_work = under_binder.contains(id)
                        && matches!(
                            self.module.expressions[*id].kind,
                            tla::Kind::Call(..)
                                | tla::Kind::LetOperator { .. }
                                | tla::Kind::Map { .. }
                                | tla::Kind::SetMap { .. }
                                | tla::Kind::SetMapCartesian { .. }
                                | tla::Kind::SetFilter { .. }
                        );
                    ((*uses > 1 || invariant_work)
                        && candidates.contains_key(id)
                        && !edges[*id].is_empty()
                        && free[*id].is_disjoint(&locals))
                    .then_some(*id)
                })
                .collect::<BTreeSet<_>>();
            if selected.is_empty() {
                continue;
            }
            let mut rewritten = BTreeMap::new();
            let mut bindings = vec![];
            for id in reachable {
                let node = self.module.expressions[id].clone();
                let mut kind = node.kind;
                children(&mut kind, |child| *child = rewritten[&child.0]);
                let value = self.module.push(kind, &node.origin);
                if let Some(ty) = candidates.get(&id).cloned() {
                    candidates.insert(value.0, ty);
                }
                let replacement = if selected.contains(&id) {
                    let symbol = self.fresh(candidates[&id].clone());
                    bindings.push((symbol, value));
                    let name = self.name(symbol);
                    self.note_rewrite("let-share", Before::Output(value.0), name, Vec::new);
                    name
                } else {
                    value
                };
                rewritten.insert(id, replacement);
            }
            let value = rewritten[&root];
            let wrapped = self.node(tla::Kind::Let { bindings, value });
            self.module.definitions[definition].value = wrapped;
            self.note_rewrite("let-share", Before::Output(value.0), wrapped, Vec::new);
        }
        self.end_pass();
        if self.tla_passes.let_share {
            let copies = self.share_under_quantifiers(&candidates, &shared_roots);
            for (old, new) in copies {
                if let Some(ty) = candidates.get(&old).cloned() {
                    candidates.insert(new, ty);
                }
            }
            self.share_above_binders(&candidates, &shared_roots);
        }
    }
}

fn graph_row(kind: &tla::Kind, edges: &mut Vec<Vec<usize>>, free: &mut Vec<BTreeSet<SymbolId>>) {
    let mut copy = kind.clone();
    let mut ids = vec![];
    children(&mut copy, |id| ids.push(id.0));
    let mut names = BTreeSet::new();
    if let tla::Kind::Name(s) | tla::Kind::Prime(s) = kind {
        names.insert(*s);
    }
    for child in &ids {
        names.extend(free[*child].iter().copied());
    }
    for binder in bound(kind) {
        names.remove(&binder);
    }
    free.push(names);
    edges.push(ids);
}

fn post_order(
    root: usize,
    edges: &[Vec<usize>],
    seen: &mut BTreeSet<usize>,
    order: &mut Vec<usize>,
) {
    let mut pending = vec![(root, false)];
    while let Some((id, done)) = pending.pop() {
        if done {
            order.push(id);
        } else if seen.insert(id) {
            pending.push((id, true));
            pending.extend(edges[id].iter().map(|child| (*child, false)));
        }
    }
}

mod above_binders;
mod keys;
mod under_quantifiers;

#[derive(Default)]
pub(super) struct ValueKeys(keys::Keys);

impl ValueKeys {
    pub(super) fn key(&mut self, module: &tla::Module, id: TlaId) -> usize {
        self.0.key(module, id, &BTreeMap::new())
    }
}
