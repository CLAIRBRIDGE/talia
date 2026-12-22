use super::*;

impl Lowering<'_> {
    pub(super) fn special_maps(&mut self, id: CoreExprId, kind: source::ExprKind) -> Option<TlaId> {
        use source::{Builtin as B, ExprKind as E};
        let result = match kind {
            E::Index(source, key) if !self.apalache || self.fixed_read_key(source, key) => {
                let ValueType::Map(_, _) = self.source.expression(source).ty else {
                    return None;
                };
                if self.fixed_read_key(source, key) {
                    let map = self.expression(source);
                    let key = self.expression(key);
                    let found = self.index(map, key);
                    if self.removed("fixed-read-key", tla::FactClass::State) {
                        let domain = self.domain(map);
                        let inside = self.contains(key, domain);
                        return Some(self.fact_guard("fixed-read-key", inside, found));
                    }
                    return Some(found);
                }
                let map = self.expression(source);
                if matches!(self.module.expressions[map.0].kind, tla::Kind::Name(_)) {
                    return None;
                }
                let symbol = self.fresh(self.source.expression(source).ty.clone());
                let shared = self.name(symbol);
                let key_value = self.expression(key);
                let domain = self.domain(shared);
                let inside = self.contains(key_value, domain);
                let message = self.lookup_message();
                let assertion = self.assertion(inside, message);
                let found = self.index(shared, key_value);
                let fallback = self.lookup_default(source, key);
                let value = self.if_then_else(assertion, found, fallback);
                self.node(tla::Kind::Let {
                    bindings: vec![(symbol, map)],
                    value,
                })
            }
            E::Map {
                binders,
                value: body,
            } => {
                let domains = binders
                    .iter()
                    .map(|(_, domain)| *domain)
                    .collect::<Vec<_>>();
                let binders = binders
                    .into_iter()
                    .map(|(binder, domain)| (binder, self.expression(domain)))
                    .collect();
                let value = self.expression(body);
                let map = self.map_from_keys(id, binders, value);
                self.force_lazy(id, map, &domains, body)
            }
            E::MapLiteral(entries) => {
                if entries.is_empty() {
                    let ValueType::Map(key, value) = self.source.expression(id).ty.clone() else {
                        unreachable!("checked map literal type")
                    };
                    return Some(self.empty_map(&key, &value));
                }
                self.map_literal(entries)
            }
            E::MapUpdate {
                source,
                entries,
                fixed,
            } => {
                let mut map = self.expression(source);
                let ValueType::Map(key_type, _) = self.source.expression(source).ty.clone() else {
                    unreachable!("checked map update source")
                };
                for (key, value) in entries {
                    let saved = self.origin.clone();
                    self.origin = self.source.expression(key).origin.clone();
                    let proven = self.fixed_key(source, key);
                    let key = self.expression(key);
                    let value = self.expression(value);
                    let binder = self.fresh(key_type.as_ref().clone());
                    let updated = if fixed || proven {
                        self.node(tla::Kind::FunctionExcept {
                            source: map,
                            entries: vec![(vec![key], value)],
                        })
                    } else {
                        generated::constructor_insert(self, binder, map, key, value)
                    };
                    if proven && self.removed("fixed-update-key", tla::FactClass::State) {
                        let domain = self.domain(map);
                        let inside = self.contains(key, domain);
                        map = self.fact_guard("fixed-update-key", inside, updated);
                    } else if fixed && !proven {
                        let domain = self.domain(map);
                        let inside = self.contains(key, domain);
                        let message = self.message("map update key is outside the fixed domain");
                        let assertion = self.assertion(inside, message);
                        map = self.if_then_else(assertion, updated, map);
                    } else {
                        map = updated;
                    }
                    self.origin = saved;
                }
                map
            }
            E::Builtin(B::MapContains, arguments) => {
                let map = self.expression(arguments[0]);
                let key = self.expression(arguments[1]);
                let domain = self.domain(map);
                self.contains(key, domain)
            }
            E::Builtin(B::MapSize, arguments) => {
                let map = self.expression(arguments[0]);
                let domain = self.domain(map);
                self.cardinality(domain)
            }
            _ => return None,
        };
        Some(result)
    }
}
