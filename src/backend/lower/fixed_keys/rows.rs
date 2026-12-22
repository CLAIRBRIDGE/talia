use super::*;

impl KeyProofs {
    pub(in crate::backend::lower) fn map_domain(
        &self,
        model: &source::Model,
        map: CoreExprId,
    ) -> Option<CoreExprId> {
        use source::ExprKind as E;
        match &model.expression(map).kind {
            E::Name(state) => model
                .fixed_domains
                .iter()
                .find_map(|(s, domain)| (*s == *state).then_some(*domain)),
            E::Index(outer, key) => {
                let E::Name(state) = model.expression(*outer).kind else {
                    return None;
                };
                let outer_domain = self.map_domain(model, *outer)?;
                self.member(model, *key, outer_domain, 64)
                    .then(|| self.rows.get(&state).copied())
                    .flatten()
            }
            _ => None,
        }
    }

    pub(super) fn row_key(&self, model: &source::Model, state: SymbolId, key: CoreExprId) -> bool {
        self.rows
            .get(&state)
            .is_some_and(|domain| self.member(model, key, *domain, 64))
    }

    fn closed_domain(&self, model: &source::Model, id: CoreExprId, fuel: usize) -> bool {
        use source::{ExprKind as E, SymbolKind as S};
        if fuel == 0 {
            return false;
        }
        match &model.expression(id).kind {
            E::Literal(_) => true,
            E::Name(symbol) => {
                model.symbol(*symbol).kind == S::Parameter
                    || self
                        .value(model, *symbol)
                        .is_some_and(|value| self.closed_domain(model, value, fuel - 1))
            }
            E::Unary(_, value) => self.closed_domain(model, *value, fuel - 1),
            E::Binary(_, left, right) => {
                self.closed_domain(model, *left, fuel - 1)
                    && self.closed_domain(model, *right, fuel - 1)
            }
            E::Builtin(_, args) | E::Tuple(args) => args
                .iter()
                .all(|arg| self.closed_domain(model, *arg, fuel - 1)),
            _ => false,
        }
    }

    pub(super) fn infer_state_subsets(&mut self, model: &source::Model) {
        use source::{ActionKind as A, Write as W};
        let targets: Vec<_> = model
            .fixed_domains
            .iter()
            .map(|(_, domain)| *domain)
            .collect();
        let states: std::collections::BTreeSet<_> = model
            .actions
            .iter()
            .filter_map(|action| match &action.kind {
                A::Updates(updates) => Some(&updates.writes),
                _ => None,
            })
            .flatten()
            .filter_map(|write| match write {
                W::Set { state, .. } => Some(*state),
                _ => None,
            })
            .collect();
        for state in states {
            for target in &targets {
                let valid = model.actions.iter().all(|action| {
                    let A::Updates(updates) = &action.kind else {
                        return true;
                    };
                    updates.writes.iter().all(|write| match write {
                        W::Set {
                            state: s, value, ..
                        } if *s == state => self.only_gains(model, state, *value, *target, 64),
                        W::Uniform { state: s, .. } | W::Entries { state: s, .. } => *s != state,
                        _ => true,
                    })
                });
                if valid {
                    self.state_subsets.entry(state).or_default().push(*target);
                }
            }
        }
    }

    fn only_gains(
        &self,
        model: &source::Model,
        state: SymbolId,
        value: CoreExprId,
        target: CoreExprId,
        fuel: usize,
    ) -> bool {
        use source::{Builtin as B, ExprKind as E};
        if fuel == 0 {
            return false;
        }
        let fuel = fuel - 1;
        match &model.expression(value).kind {
            E::Name(symbol) if *symbol == state => true,
            E::Builtin(B::SetEmpty, _) => true,
            E::Builtin(B::SetOf, args) => args
                .iter()
                .all(|arg| self.member(model, *arg, target, fuel)),
            E::Builtin(B::SetInsert, args) => {
                self.only_gains(model, state, args[0], target, fuel)
                    && self.member(model, args[1], target, fuel)
            }
            E::Builtin(B::SetUnion, args) => args
                .iter()
                .all(|arg| self.only_gains(model, state, *arg, target, fuel)),
            E::Builtin(B::SetDifference | B::SetRemove | B::SetIntersect, args) => {
                self.only_gains(model, state, args[0], target, fuel)
            }
            _ => self.subset(model, value, target, fuel),
        }
    }

    pub(super) fn infer_rows(&mut self, model: &source::Model) {
        use source::{ActionKind as A, ExprKind as E, Phase, Write as W};
        for (state, outer_domain) in &model.fixed_domains {
            let candidate = model.actions.iter().find_map(|action| {
                let A::Updates(updates) = &action.kind else {
                    return None;
                };
                if updates.phase != Phase::Initial {
                    return None;
                }
                updates.writes.iter().find_map(|write| {
                    if let W::Uniform {
                        state: s,
                        domain: outer,
                        value,
                        ..
                    } = write
                    {
                        if s != state || !self.same(model, *outer, *outer_domain, 64) {
                            return None;
                        }
                        let E::Map { binders, .. } = &model.expression(*value).kind else {
                            return None;
                        };
                        return (binders.len() == 1 && self.closed_domain(model, binders[0].1, 64))
                            .then_some(binders[0].1);
                    }
                    let W::Set {
                        state: s, value, ..
                    } = write
                    else {
                        return None;
                    };
                    if s != state {
                        return None;
                    }
                    let E::Map { binders, value } = &model.expression(*value).kind else {
                        return None;
                    };
                    if binders.len() != 1 || !self.same(model, binders[0].1, *outer_domain, 64) {
                        return None;
                    }
                    let E::Map { binders, .. } = &model.expression(*value).kind else {
                        return None;
                    };
                    (binders.len() == 1 && self.closed_domain(model, binders[0].1, 64))
                        .then_some(binders[0].1)
                })
            });
            let Some(domain) = candidate else { continue };
            let valid = model.actions.iter().all(|action| {
                let A::Updates(updates) = &action.kind else {
                    return true;
                };
                updates.writes.iter().all(|write| match write {
                    W::Keep(_) => true,
                    W::Set {
                        state: s, value, ..
                    } if s == state => {
                        let E::Map { binders, value } = &model.expression(*value).kind else {
                            return false;
                        };
                        binders.len() == 1
                            && self.same(model, binders[0].1, *outer_domain, 64)
                            && self.row_preserved(
                                model,
                                *state,
                                *outer_domain,
                                domain,
                                *value,
                                updates.phase != Phase::Initial,
                                64,
                            )
                    }
                    W::Uniform {
                        state: s,
                        domain: outer,
                        value,
                        ..
                    } if s == state => {
                        self.same(model, *outer, *outer_domain, 64)
                            && self.row_preserved(
                                model,
                                *state,
                                *outer_domain,
                                domain,
                                *value,
                                updates.phase != Phase::Initial,
                                64,
                            )
                    }
                    W::Entries {
                        state: s, entries, ..
                    } if s == state => {
                        updates.phase != Phase::Initial
                            && entries.iter().all(|entry| {
                                self.member(model, entry.keys[0], *outer_domain, 64)
                                    && match entry.keys.as_slice() {
                                        [_] => self.row_preserved(
                                            model,
                                            *state,
                                            *outer_domain,
                                            domain,
                                            entry.value,
                                            true,
                                            64,
                                        ),
                                        [_, key] => self.member(model, *key, domain, 64),
                                        _ => false,
                                    }
                            })
                    }
                    _ => true,
                })
            });
            if valid {
                self.rows.insert(*state, domain);
            }
        }
    }

    fn row_preserved(
        &self,
        model: &source::Model,
        state: SymbolId,
        outer: CoreExprId,
        domain: CoreExprId,
        row: CoreExprId,
        allow_previous: bool,
        fuel: usize,
    ) -> bool {
        use source::{Builtin as B, ExprKind as E};
        if fuel == 0 {
            return false;
        }
        match &model.expression(row).kind {
            E::Map { binders, .. } => {
                binders.len() == 1 && self.same(model, binders[0].1, domain, fuel)
            }
            E::Index(map, key) if allow_previous => {
                matches!(model.expression(*map).kind, E::Name(s) if s == state)
                    && self.member(model, *key, outer, fuel)
            }
            E::Name(other) => model
                .fixed_domains
                .iter()
                .any(|(symbol, fixed)| symbol == other && self.same(model, *fixed, domain, fuel)),
            E::MapUpdate {
                source, entries, ..
            } => {
                self.row_preserved(
                    model,
                    state,
                    outer,
                    domain,
                    *source,
                    allow_previous,
                    fuel - 1,
                ) && entries
                    .iter()
                    .all(|(key, _)| self.member(model, *key, domain, fuel))
            }
            E::Builtin(B::MapInsert, args) => {
                self.row_preserved(
                    model,
                    state,
                    outer,
                    domain,
                    args[0],
                    allow_previous,
                    fuel - 1,
                ) && self.member(model, args[1], domain, fuel)
            }
            _ => false,
        }
    }
}
