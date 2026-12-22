use super::*;
use source::{ActionKind as A, DefinitionKind as D, ExprKind as E, SymbolKind as S};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct GuardedUpdates {
    covered: BTreeSet<CoreActionId>,
    pending: Vec<(TlaId, TlaId, tla::Kind)>,
}

impl GuardedUpdates {
    pub(super) fn new(model: &source::Model, checked: &Checked, ordinary_apalache: bool) -> Self {
        if !ordinary_apalache {
            return Self::default();
        }
        let actions = model
            .definitions
            .iter()
            .filter_map(|d| match d.kind {
                D::Action { body, .. } => Some((d.symbol, body)),
                _ => None,
            })
            .collect::<BTreeMap<_, _>>();
        let Some((&step, &body)) = actions.iter().find(|(s, _)| {
            let symbol = model.symbol(**s);
            symbol.source_name == "step" && symbol.kind == S::Action
        }) else {
            return Self::default();
        };
        if checked.declarations.iter().any(|d| {
            matches!(&d.kind, ast::DeclKind::Spec { refinements, .. } if !refinements.is_empty())
        }) || model.definitions.iter().any(|d| {
            matches!(d.kind, D::Spec { step: selected, .. } if selected != step)
        }) || model.symbols.iter().any(|s| s.source_name.starts_with("$enabled$"))
            || model.expressions.iter().any(|e| {
            matches!(e.kind, E::Name(s) | E::Operator(s) | E::Call(s, _)
                if matches!(model.symbol(s).kind, S::Action | S::Branch))
        }) {
            return Self::default();
        }
        let mut covered = BTreeSet::new();
        let mut done = BTreeSet::new();
        let mut visiting = BTreeSet::new();
        let mut pending = vec![(body, false, false)];
        pending.extend(model.definitions.iter().filter_map(|d| match d.kind {
            D::Init(body) => Some((body, true, false)),
            _ => None,
        }));
        while let Some((id, init, exit)) = pending.pop() {
            if exit {
                visiting.remove(&id);
                done.insert((id, init));
                continue;
            }
            if done.contains(&(id, init)) {
                continue;
            }
            if !visiting.insert(id) {
                return Self::default();
            }
            pending.push((id, init, true));
            let mut descend = |id| pending.push((id, init, false));
            match &model.actions[id.0].kind {
                A::Updates(updates) if !init && updates.phase == source::Phase::Next => {
                    covered.insert(id);
                }
                A::Updates(updates) if init && updates.phase == source::Phase::Initial => {}
                A::Choice(bodies) => bodies.iter().copied().for_each(descend),
                A::Guard { condition, body }
                | A::Bound {
                    domain: condition,
                    body,
                    ..
                } if model.expression(*condition).effect.base <= source::Level::State => {
                    descend(*body);
                }
                A::Invoke(name, args)
                    if !init && args.iter().all(|&arg| total_argument(model, arg)) =>
                {
                    let Some(&body) = actions.get(name) else {
                        return Self::default();
                    };
                    descend(body);
                }
                _ => return Self::default(),
            }
        }
        Self {
            covered,
            pending: vec![],
        }
    }

    pub(super) fn covers(&self, id: CoreActionId) -> bool {
        self.covered.contains(&id)
    }
}

fn total_argument(model: &source::Model, id: CoreExprId) -> bool {
    match model.expression(id).kind {
        E::Literal(_) => true,
        E::Name(s) => model.symbol(s).kind == S::Local,
        _ => false,
    }
}

impl Lowering<'_> {
    pub(super) fn remember_guarded_update(&mut self, key: CoreExprId, slot: TlaId) {
        use tla::{Binary, Kind as K, Unary};
        if self.source.expression(key).ty != ValueType::Int || !total_argument(self.source, key) {
            return;
        }
        let kind = |id: TlaId| &self.module.expressions[id.0].kind;
        if let K::And(clauses) = kind(slot)
            && let [check, assignment] = clauses.as_slice()
            && let K::Call(assert, args) = kind(*check)
            && matches!(kind(*assert), K::Builtin(tla::Builtin::Assert))
            && let [condition, _] = args.as_slice()
            && let K::Binary(Binary::Implies, active, present) = kind(*condition)
            && matches!(kind(*active), K::Literal(tla::Literal::Bool(true)))
            && let K::Binary(Binary::In, key, domain) = kind(*present)
            && let K::Unary(Unary::Domain, map) = kind(*domain)
            && let K::Name(state) = kind(*map)
            && let K::Binary(Binary::Equal, target, rhs) = kind(*assignment)
            && matches!(kind(*target), K::Prime(next) if next == state)
            && let K::Map { binders, value } = kind(*rhs)
            && let [(binder, union)] = binders.as_slice()
            && let K::Binary(Binary::Union, old_domain, added) = kind(*union)
            && self.runtime_same_expression(*old_domain, *domain)
            && let K::Set(keys) = kind(*added)
            && keys.as_slice() == [*key]
            && let K::If { condition, yes, no } = kind(*value)
            && let K::Binary(Binary::Equal, index, selected) = kind(*condition)
            && matches!(kind(*index), K::Name(s) if s == binder)
            && selected == key
            && let K::Index(old_map, old_index) = kind(*no)
            && self.runtime_same_expression(*old_map, *map)
            && matches!(kind(*old_index), K::Name(s) if s == binder)
        {
            self.guarded_updates.pending.push((
                *check,
                *rhs,
                K::FunctionExcept {
                    source: *map,
                    entries: vec![(vec![*key], *yes)],
                },
            ));
        }
    }

    pub(super) fn replace_guarded_updates<'a>(
        &mut self,
        fallback: impl Iterator<Item = (&'a String, &'a ast::Span)>,
    ) {
        let fallback = fallback.collect::<BTreeSet<_>>();
        for (check, rhs, replacement) in std::mem::take(&mut self.guarded_updates.pending) {
            let node = &self.module.expressions[check.0];
            let tla::Kind::Call(_, args) = &node.kind else {
                continue;
            };
            let tla::Kind::Literal(tla::Literal::String(message)) =
                &self.module.expressions[args[1].0].kind
            else {
                continue;
            };
            if fallback.contains(&(message, &node.origin)) {
                self.module.expressions[rhs.0].kind = replacement;
            }
        }
    }
}
