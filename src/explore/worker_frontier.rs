use super::*;

pub(super) struct LevelEntry<'a> {
    entry: Mutex<Option<FrontierEntry<'a>>>,
    #[cfg(test)]
    _kept_probe: Option<Arc<()>>,
}

impl<'a> LevelEntry<'a> {
    pub(super) fn empty() -> Self {
        Self {
            entry: Mutex::new(None),
            #[cfg(test)]
            _kept_probe: None,
        }
    }

    pub(super) fn is_some(&mut self) -> bool {
        self.entry
            .get_mut()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .is_some()
    }

    pub(super) fn put(&mut self, entry: FrontierEntry<'a>) {
        debug_assert!(!self.is_some(), "an ID is queued once");
        *self = Self::new(entry);
    }

    pub(super) fn new(entry: FrontierEntry<'a>) -> Self {
        #[cfg(test)]
        let probe = entry
            .2
            .as_ref()
            .and_then(|_| KEPT_PROBE.with(|slot| slot.borrow().upgrade()));
        Self {
            entry: Mutex::new(Some(entry)),
            #[cfg(test)]
            _kept_probe: probe,
        }
    }

    pub(super) fn get(&mut self) -> &mut FrontierEntry<'a> {
        self.entry
            .get_mut()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .as_mut()
            .expect("a level that no worker expands has each entry")
    }

    pub(super) fn take(&self) -> FrontierEntry<'a> {
        self.entry
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .take()
            .expect("one worker takes a position, once")
    }
}

pub(super) fn frontier_bytes(
    frontier: &mut [LevelEntry<'_>],
    states: &StateTable,
) -> memory::FrontierBytes {
    let mut bytes = memory::FrontierBytes::default();
    for entry in frontier.iter_mut() {
        let (id, encoded, _) = entry.get();
        bytes.push(encoded, states.row(*id));
    }
    bytes.total = bytes
        .total
        .saturating_add(frontier.len() * SLOT_BYTES)
        .saturating_add(kept_value_bytes(frontier));
    bytes
}

const SLOT_BYTES: usize =
    std::mem::size_of::<LevelEntry<'static>>() - std::mem::size_of::<EncodedState>();

pub(super) fn frontier_pair_bytes(
    current: &mut [LevelEntry<'_>],
    next: &mut [LevelEntry<'_>],
    states: &StateTable,
) -> memory::FrontierBytes {
    let mut bytes = frontier_bytes(current, states);
    let other = frontier_bytes(next, states);
    bytes.total = bytes.total.saturating_add(other.total);
    bytes.shared = bytes.shared.saturating_add(other.shared);
    bytes
}

fn kept_value_bytes(frontier: &mut [LevelEntry<'_>]) -> usize {
    frontier
        .iter_mut()
        .filter_map(|entry| entry.get().2.as_ref())
        .map(|values| values.0.capacity() * std::mem::size_of::<Value<'_>>())
        .sum()
}

#[cfg(test)]
thread_local! {
    static KEPT_PROBE: std::cell::RefCell<std::sync::Weak<()>> =
        const { std::cell::RefCell::new(std::sync::Weak::new()) };
    static COLLECTION_CHECKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(super) struct KeptProbe(Arc<()>);

#[cfg(test)]
impl KeptProbe {
    pub(super) fn new() -> Self {
        let probe = Self(Arc::new(()));
        KEPT_PROBE.with(|slot| *slot.borrow_mut() = Arc::downgrade(&probe.0));
        COLLECTION_CHECKS.with(|checks| checks.set(0));
        probe
    }

    pub(super) fn live(&self) -> usize {
        Arc::strong_count(&self.0) - 1
    }

    pub(super) fn collections(&self) -> usize {
        COLLECTION_CHECKS.with(|checks| checks.get())
    }
}

#[cfg(test)]
impl Drop for KeptProbe {
    fn drop(&mut self) {
        KEPT_PROBE.with(|slot| *slot.borrow_mut() = std::sync::Weak::new());
    }
}

#[cfg(test)]
pub(super) fn assert_no_kept_entries() {
    KEPT_PROBE.with(|slot| {
        if let Some(probe) = slot.borrow().upgrade() {
            assert_eq!(Arc::strong_count(&probe), 2, "kept frontier at collection");
            COLLECTION_CHECKS.with(|checks| checks.set(checks.get() + 1));
        }
    });
}

#[test]
fn the_frontier_term_counts_each_slot() {
    let states = StateTable::new();
    let mut frontier: Vec<LevelEntry<'_>> = (0..3)
        .map(|id| LevelEntry::new((id, EncodedState::from_bytes(vec![1, 2]), None)))
        .collect();
    let bytes = frontier_bytes(&mut frontier, &states);
    assert_eq!(bytes.total, 3 * std::mem::size_of::<LevelEntry<'_>>());
    assert_eq!(bytes.shared, 0);
}
