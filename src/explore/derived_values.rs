use super::super::*;

#[derive(Default)]
pub(in super::super) struct Owner<'a> {
    inputs: std::sync::OnceLock<Vec<usize>>,
    parameters: std::sync::OnceLock<Vec<usize>>,
    state_only: std::sync::OnceLock<Vec<bool>>,
    single: bool,
    tables: eval_cache::WorkerCaches<Table<'a>>,
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub(in super::super) struct Key<'a> {
    symbol: SymbolId,
    bindings: Vec<(usize, Value<'a>)>,
}

impl<'a> Owner<'a> {
    pub(in super::super) fn key(
        &self,
        model: &core::Model,
        symbol: SymbolId,
        environment: &Environment<'a>,
    ) -> Key<'a> {
        let state_only = self
            .state_only
            .get_or_init(|| super::super::dependencies::state_only_values(model));
        if state_only[symbol.0] {
            let parameters = self.parameters.get_or_init(|| {
                model
                    .symbols
                    .iter()
                    .enumerate()
                    .filter_map(|(id, symbol)| {
                        matches!(symbol.kind, SymbolKind::Parameter).then_some(id)
                    })
                    .collect()
            });
            return Key {
                symbol,
                bindings: parameters
                    .iter()
                    .filter_map(|&id| environment[id].map(|value| (id, value)))
                    .collect(),
            };
        }
        let inputs = self.inputs.get_or_init(|| {
            model
                .symbols
                .iter()
                .enumerate()
                .filter_map(|(id, symbol)| {
                    matches!(
                        symbol.kind,
                        SymbolKind::Parameter | SymbolKind::Local | SymbolKind::State
                    )
                    .then_some(id)
                })
                .collect()
        });
        Key {
            symbol,
            bindings: inputs
                .iter()
                .filter_map(|&id| environment[id].map(|value| (id, value)))
                .collect(),
        }
    }
}

#[derive(Default)]
struct Table<'a> {
    slots: [Slot<'a>; 2],
    active: usize,
    #[cfg(test)]
    evaluations: usize,
}

#[derive(Default)]
struct Slot<'a> {
    state: Option<State<'a>>,
    values: HashMap<Key<'a>, Value<'a>>,
}

impl<'a> Table<'a> {
    fn context(&mut self, state: Option<&State<'a>>, pair: bool) {
        if self.slots[self.active].state.as_ref() == state {
            return;
        }
        if pair {
            let other = 1 - self.active;
            self.active = other;
            if self.slots[other].state.as_ref() == state {
                return;
            }
        }
        let slot = &mut self.slots[self.active];
        match (&mut slot.state, state) {
            (Some(old), Some(new)) => old.0.clone_from(&new.0),
            (old, new) => *old = new.cloned(),
        }
        slot.values.clear();
    }

    fn values(&mut self) -> &mut HashMap<Key<'a>, Value<'a>> {
        &mut self.slots[self.active].values
    }
}

impl<'a> Owner<'a> {
    pub(in super::super) fn get(
        &self,
        state: Option<&State<'a>>,
        key: &Key<'a>,
    ) -> Option<Value<'a>> {
        self.tables.with(|table| {
            table.context(state, !self.single);
            crate::count!(derived_lookups);
            let value = table.values().get(key).cloned();
            #[cfg(test)]
            if value.is_none() {
                table.evaluations += 1;
            }
            value
        })
    }

    pub(in super::super) fn insert(
        &self,
        state: Option<&State<'a>>,
        key: Key<'a>,
        value: Value<'a>,
    ) {
        self.tables.with(|table| {
            table.context(state, !self.single);
            crate::count!(derived_recomputes);
            table.values().insert(key, value);
        });
    }

    pub(in super::super) fn with_worker<R>(&self, f: impl FnOnce() -> R) -> R {
        self.tables.scope(f)
    }

    pub(in super::super) fn set_single(&mut self, single: bool) {
        self.single = single;
    }

    pub(in super::super) fn parked_bytes(&self) -> usize {
        self.tables.parked_bytes(|table| {
            table.slots.iter().fold(0usize, |bytes, slot| {
                let table_bytes = memory::eval_map_bytes(&slot.values);
                let keys = slot.values.keys().fold(table_bytes, |bytes, key| {
                    bytes.saturating_add(memory::vec_bytes(&key.bindings))
                });
                let state = slot
                    .state
                    .as_ref()
                    .map_or(0, |state| memory::vec_bytes(&state.0));
                bytes.saturating_add(keys).saturating_add(state)
            })
        })
    }

    pub(in super::super) fn parked_index_bytes(&self) -> usize {
        self.inputs
            .get()
            .map_or(0, memory::vec_bytes)
            .saturating_add(self.parameters.get().map_or(0, memory::vec_bytes))
            .saturating_add(self.state_only.get().map_or(0, memory::vec_bytes))
    }

    pub(in super::super) fn clear(&self) {
        self.tables.clear();
    }
}

#[cfg(test)]
#[path = "derived_values_tests.rs"]
mod tests;
