use super::*;

impl Lowering<'_> {
    pub(super) fn entry_checks_impl(
        &mut self,
        state: SymbolId,
        fixed: bool,
        id: EntriesId,
    ) -> NodesId {
        let saved = self.origin.clone();
        let entries = self.entries[id.0].clone();
        let mut checks = vec![];
        let mut previous: Vec<(Vec<CoreExprId>, Vec<TlaId>, TlaId, ast::Span)> = vec![];
        for entry in entries {
            self.origin = entry.origin.clone();
            let keys: Vec<_> = entry.keys.iter().map(|key| self.expression(*key)).collect();
            let active = entry
                .guard
                .map(|guard| self.expression(guard))
                .unwrap_or_else(|| self.truth());
            let proven = self.fixed_state_key(state, entry.keys[0]);
            let restore = proven && self.removed("fixed-state-key", tla::FactClass::State);
            if fixed && (!proven || restore) {
                let map = self.name(state);
                let domain = self.domain(map);
                let present = self.contains(keys[0], domain);
                let valid = self.implies(active, present);
                let message = self.domain_message();
                let message = self.fact_text(restore, "fixed-state-key", message);
                checks.push(self.assertion(valid, message));
            }
            let proven = keys.len() > 1 && self.fixed_state_path(state, &entry.keys);
            let restore = proven && self.removed("fixed-state-path", tla::FactClass::State);
            let lookups = if restore {
                keys.len()
            } else if proven {
                0
            } else {
                keys.len() - 1
            };
            let mut map = self.name(state);
            for key in keys.iter().take(lookups) {
                let domain = self.domain(map);
                let present = self.contains(*key, domain);
                let present = self.implies(active, present);
                let message = self.lookup_message();
                let message = self.fact_text(restore, "fixed-state-path", message);
                checks.push(self.assertion(present, message));
                map = self.index(map, *key);
            }
            for (prior_keys, prior, prior_active, origin) in &previous {
                if paths::disjoint_literal_prefix(self, prior, &keys) {
                    continue;
                }
                let differ = self.paths_differ(prior_keys, &entry.keys);
                let restore = differ && self.removed("distinct-paths", tla::FactClass::Local);
                if differ && !restore {
                    continue;
                }
                self.overlap_origin = Some(origin.clone());
                let mut equalities: Vec<_> = prior
                    .iter()
                    .zip(&keys)
                    .map(|(left, right)| self.equal(*left, *right))
                    .collect();
                equalities.push(*prior_active);
                equalities.push(active);
                let overlap = self.node(tla::Kind::And(equalities));
                let distinct = self.node(tla::Kind::Unary(tla::Unary::Not, overlap));
                let message = self.overlap_message();
                let message = self.fact_text(restore, "distinct-paths", message);
                checks.push(self.assertion(distinct, message));
            }
            self.overlap_origin = None;
            previous.push((entry.keys, keys, active, entry.origin));
        }
        self.origin = saved;
        self.list(checks)
    }
    pub(super) fn insert_impl(
        &mut self,
        binder: SymbolId,
        source: TlaId,
        key: TlaId,
        value: TlaId,
    ) -> TlaId {
        if self.apalache {
            let domain = self.domain(source);
            let singleton = self.singleton(key);
            let domain = self.union(domain, singleton);
            let name = self.name(binder);
            let same = self.equal(name, key);
            let old = self.index(source, name);
            let value = self.if_then_else(same, value, old);
            self.map(binder, domain, value)
        } else {
            let entry = self.node(tla::Kind::FunctionLiteral(vec![(key, value)]));
            if matches!(self.module.expressions[source.0].kind, tla::Kind::Name(s)
                if self.source.symbols.get(s.0).is_some_and(|s| s.kind == source::SymbolKind::State))
            {
                return self.node(tla::Kind::Binary(tla::Binary::Override, entry, source));
            }
            let symbol = self.special(
                &format!("local_generated_{}", self.module.symbols.len()),
                None,
            );
            let shared = self.name(symbol);
            let domain = self.domain(shared);
            let empty = self.node(tla::Kind::Set(vec![]));
            let is_empty = self.equal(domain, empty);
            let extended = self.node(tla::Kind::Binary(tla::Binary::Override, entry, shared));
            let value = self.if_then_else(is_empty, entry, extended);
            self.node(tla::Kind::Let {
                bindings: vec![(symbol, source)],
                value,
            })
        }
    }
    pub(super) fn updated_map_impl(&mut self, state: SymbolId, id: EntriesId) -> TlaId {
        let saved = self.origin.clone();
        let entries = self.entries[id.0].clone();
        if entries.iter().any(|entry| entry.guard.is_some()) {
            let mut map = self.name(state);
            let state_type = self.source.symbol(state).ty.clone().unwrap();
            for entry in entries {
                self.origin = entry.origin;
                let direct = self.fixed_state_path(state, &entry.keys);
                let keys = entry
                    .keys
                    .into_iter()
                    .map(|key| self.expression(key))
                    .collect::<Vec<_>>();
                let value = self.expression(entry.value);
                let updated = if direct {
                    self.node(tla::Kind::FunctionExcept {
                        source: map,
                        entries: vec![(keys, value)],
                    })
                } else {
                    insert_path(self, map, &state_type, &keys, value)
                };
                if let Some(guard) = entry.guard {
                    let condition = self.expression(guard);
                    map = self.node(tla::Kind::If {
                        condition,
                        yes: updated,
                        no: map,
                    });
                } else {
                    map = updated;
                }
            }
            self.origin = saved;
            return map;
        }
        if entries.iter().any(|entry| entry.keys.len() > 1) {
            let proven = entries
                .iter()
                .all(|entry| self.fixed_state_path(state, &entry.keys));
            let source = self.name(state);
            let lowered = entries
                .iter()
                .cloned()
                .map(|entry| {
                    self.origin = entry.origin;
                    (
                        entry
                            .keys
                            .into_iter()
                            .map(|key| self.expression(key))
                            .collect(),
                        self.expression(entry.value),
                    )
                })
                .collect::<Vec<_>>();
            let direct = self.node(tla::Kind::FunctionExcept {
                source,
                entries: lowered.clone(),
            });
            if proven {
                self.origin = saved;
                return direct;
            }
            let mut extended = source;
            let state_type = self.source.symbol(state).ty.clone().unwrap();
            for (keys, value) in &lowered {
                extended = insert_path(self, extended, &state_type, keys, *value);
            }
            let present = lowered
                .iter()
                .map(|(keys, _)| path_present(self, source, keys))
                .collect();
            let present = self.node(tla::Kind::And(present));
            self.origin = saved;
            return self.node(tla::Kind::If {
                condition: present,
                yes: direct,
                no: extended,
            });
        }
        let mut map = self.name(state);
        let ValueType::Map(key_type, _) = self.source.symbol(state).ty.clone().unwrap() else {
            unreachable!()
        };
        for entry in entries {
            self.origin = entry.origin;
            let key = self.expression(entry.keys[0]);
            let value = self.expression(entry.value);
            let binder = self.fresh(key_type.as_ref().clone());
            map = if self.fixed_state_key(state, entry.keys[0]) {
                self.node(tla::Kind::FunctionExcept {
                    source: map,
                    entries: vec![(vec![key], value)],
                })
            } else {
                generated::constructor_insert(self, binder, map, key, value)
            };
        }
        self.origin = saved;
        map
    }
}
