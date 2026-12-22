use super::*;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ValueSet<'a>(ArenaSlice<'a, Value<'a>>);

impl<'a> ValueSet<'a> {
    pub(super) fn from_sorted_slice(arena: &'a ArenaStorage, values: &[Value<'a>]) -> Self {
        debug_assert!(values.windows(2).all(|pair| pair[0] < pair[1]));
        crate::count!(set_from_sorted);
        Self(arena.values_from_slice(values))
    }

    pub(super) fn from_sorted_interned(values: ArenaSlice<'a, Value<'a>>) -> Self {
        debug_assert!(values.windows(2).all(|pair| pair[0] < pair[1]));
        Self(values)
    }

    pub(super) fn interned(&self) -> ArenaSlice<'a, Value<'a>> {
        self.0
    }
    pub(super) fn identity(&self) -> usize {
        self.0.identity()
    }
    pub(super) fn same_keys(&self, keys: ArenaSlice<'a, Value<'a>>) -> bool {
        self.0 == keys
    }
    pub(super) fn mark(&self, epoch: u64) {
        self.0.mark_values(epoch);
    }
    pub(super) fn arena(&self) -> &'a ArenaStorage {
        self.0.arena()
    }
    pub fn len(&self) -> usize {
        self.0.len()
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    pub fn iter(&self) -> std::slice::Iter<'_, Value<'a>> {
        self.0.iter()
    }
    pub fn contains(&self, value: &Value<'a>) -> bool {
        self.0.binary_search(value).is_ok()
    }

    pub(super) fn contains_tuple(&self, needle: &[Value<'a>]) -> bool {
        self.0
            .binary_search_by(|candidate| {
                let Value::Tuple(values) = candidate else {
                    unreachable!("typed tuple membership")
                };
                values.as_ref().cmp(needle)
            })
            .is_ok()
    }

    pub fn insert(&mut self, value: Value<'a>) -> bool {
        let Err(index) = self.0.binary_search(&value) else {
            return false;
        };
        let mut values = ValueBuf::new();
        values.extend_from_slice(&self.0[..index]);
        values.push(value);
        values.extend_from_slice(&self.0[index..]);
        self.0 = self.0.arena().values_from_slice(values.as_slice());
        true
    }

    pub fn remove(&mut self, value: &Value<'a>) -> bool {
        let Ok(index) = self.0.binary_search(value) else {
            return false;
        };
        let mut values = ValueBuf::new();
        values.extend_from_slice(&self.0[..index]);
        values.extend_from_slice(&self.0[index + 1..]);
        self.0 = self.0.arena().values_from_slice(values.as_slice());
        true
    }

    fn merge(&self, other: &Self, take: [bool; 3]) -> Self {
        let mut values = ValueBuf::new();
        let (mut left, mut right) = (0, 0);
        while left < self.len() && right < other.len() {
            match self.0[left].cmp(&other.0[right]) {
                CmpOrdering::Less => {
                    if take[0] {
                        values.push(self.0[left]);
                    }
                    left += 1;
                }
                CmpOrdering::Equal => {
                    if take[1] {
                        values.push(self.0[left]);
                    }
                    left += 1;
                    right += 1;
                }
                CmpOrdering::Greater => {
                    if take[2] {
                        values.push(other.0[right]);
                    }
                    right += 1;
                }
            }
        }
        if take[0] {
            values.extend_from_slice(&self.0[left..]);
        }
        if take[2] {
            values.extend_from_slice(&other.0[right..]);
        }
        Self(self.0.arena().values_from_slice(values.as_slice()))
    }

    pub fn union(&self, other: &Self) -> Self {
        self.merge(other, [true, true, true])
    }
    pub fn intersection(&self, other: &Self) -> Self {
        self.merge(other, [false, true, false])
    }
    pub fn difference(&self, other: &Self) -> Self {
        self.merge(other, [true, false, false])
    }
    pub fn is_subset(&self, other: &Self) -> bool {
        let mut right = other.iter().peekable();
        self.iter().all(|left| {
            while right.peek().is_some_and(|value| *value < left) {
                right.next();
            }
            right.peek().is_some_and(|value| *value == left)
        })
    }

    #[cfg(test)]
    pub(super) fn shares_storage(&self, other: &Self) -> bool {
        std::ptr::eq(self.0.as_ptr(), other.0.as_ptr())
    }
}

impl<'a> ValueSet<'a> {
    pub fn new(arena: &'a ArenaStorage, values: impl IntoIterator<Item = Value<'a>>) -> Self {
        let mut values: Vec<_> = values.into_iter().collect();
        values.sort_unstable();
        values.dedup();
        Self(arena.values(values))
    }
    pub(in crate::explore) fn from_unsorted_vec(
        arena: &'a ArenaStorage,
        values: &mut Vec<Value<'a>>,
    ) -> Self {
        values.sort_unstable();
        values.dedup();
        Self(arena.values_from_slice(values))
    }
    pub fn empty(arena: &'a ArenaStorage) -> Self {
        Self::new(arena, [])
    }
}

impl<'a, 'b> IntoIterator for &'b ValueSet<'a> {
    type Item = &'b Value<'a>;
    type IntoIter = std::slice::Iter<'b, Value<'a>>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'a> std::fmt::Debug for ValueSet<'a> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

impl<'a> IntoIterator for ValueSet<'a> {
    type Item = Value<'a>;
    type IntoIter = std::vec::IntoIter<Value<'a>>;
    #[expect(
        clippy::unnecessary_to_owned,
        reason = "Preserve the owned iterator and its snapshot of the interned slice"
    )]
    fn into_iter(self) -> Self::IntoIter {
        self.0.to_vec().into_iter()
    }
}

pub(super) trait CollectSet<'a>: Iterator<Item = Value<'a>> + Sized {
    fn collect_set(self, arena: &'a ArenaStorage) -> ValueSet<'a> {
        ValueSet::new(arena, self)
    }
}
impl<'a, T: Iterator<Item = Value<'a>>> CollectSet<'a> for T {}
