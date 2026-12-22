use super::*;

#[derive(Default)]
pub(super) struct Successors {
    entries: HashMap<(usize, usize), Vec<EncodedState>>,
    bytes: usize,
    limit: usize,
}

impl Successors {
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    pub(super) fn for_worker(memory_limit: Option<usize>, workers: usize) -> Self {
        let mut cache = Self::new(memory_limit);
        cache.limit /= workers.max(1);
        cache
    }

    pub(super) fn new(memory_limit: Option<usize>) -> Self {
        Self {
            limit: memory_limit.map_or(8 << 20, |bytes| (bytes / 128).min(8 << 20)),
            ..Self::default()
        }
    }

    pub(super) fn contains(&self, key: (usize, usize), state: &EncodedState) -> Option<bool> {
        self.entries
            .get(&key)
            .map(|states| states.binary_search(state).is_ok())
    }

    pub(super) fn insert(&mut self, key: (usize, usize), states: Vec<EncodedState>) {
        let states: Vec<EncodedState> = states.iter().map(EncodedState::on_heap).collect();
        let bytes = states.capacity() * std::mem::size_of::<EncodedState>()
            + states
                .iter()
                .map(|state| state.allocated_bytes() - std::mem::size_of::<EncodedState>())
                .sum::<usize>()
            + 3 * std::mem::size_of::<((usize, usize), Vec<EncodedState>)>();
        if bytes > self.limit {
            return;
        }
        if self.bytes.saturating_add(bytes) > self.limit {
            self.entries = HashMap::default();
            self.bytes = 0;
        }
        debug_assert!(!self.entries.contains_key(&key));
        self.entries.insert(key, states);
        self.bytes += bytes;
    }
}
