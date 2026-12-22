use super::*;

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(C, packed(4))]
pub struct ValueMap<'a> {
    dense_base: i32,
    keys: ArenaSlice<'a, Value<'a>>,
    values: ArenaSlice<'a, Value<'a>>,
}

const NOT_DENSE: i32 = i32::MIN;

fn dense_base(keys: &[Value<'_>]) -> i32 {
    if let (Some(Value::Int(lo)), Some(Value::Int(hi))) = (keys.first(), keys.last())
        && hi
            .checked_sub(*lo)
            .and_then(|v| v.checked_add(1))
            .and_then(|v| usize::try_from(v).ok())
            == Some(keys.len())
    {
        return i32::try_from(*lo).unwrap_or(NOT_DENSE);
    }
    NOT_DENSE
}

impl<'a> ValueMap<'a> {
    pub(super) fn from_sorted_slices(
        arena: &'a ArenaStorage,
        keys: &[Value<'a>],
        values: &[Value<'a>],
    ) -> Self {
        debug_assert_eq!(keys.len(), values.len());
        debug_assert!(keys.windows(2).all(|pair| pair[0] < pair[1]));
        crate::count!(map_from_sorted);
        Self {
            dense_base: dense_base(keys),
            keys: arena.values_from_slice(keys),
            values: arena.values_from_slice(values),
        }
    }

    pub(super) fn identity(&self) -> (usize, usize) {
        let (keys, values) = (self.keys, self.values);
        (keys.identity(), values.identity())
    }
    pub(super) fn has_key_set(&self, expected: &ValueSet<'a>) -> bool {
        expected.same_keys(self.keys)
    }
    pub(super) fn mark(&self, epoch: u64) {
        let (keys, values) = (self.keys, self.values);
        keys.mark_values(epoch);
        values.mark_values(epoch);
    }
    pub(super) fn arena(&self) -> &'a ArenaStorage {
        let keys = self.keys;
        keys.arena()
    }
    #[inline]
    fn key_slice(&self) -> &'a [Value<'a>] {
        let keys = self.keys;
        keys.as_slice()
    }
    #[inline]
    fn value_slice(&self) -> &'a [Value<'a>] {
        let values = self.values;
        values.as_slice()
    }
    pub fn len(&self) -> usize {
        self.key_slice().len()
    }
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
    pub(super) fn key_set(&self) -> ValueSet<'a> {
        ValueSet::from_sorted_interned(self.keys)
    }
    pub fn keys(&self) -> std::slice::Iter<'_, Value<'a>> {
        self.key_slice().iter()
    }
    pub fn values(&self) -> std::slice::Iter<'_, Value<'a>> {
        self.value_slice().iter()
    }
    pub fn iter(
        &self,
    ) -> std::iter::Zip<std::slice::Iter<'_, Value<'a>>, std::slice::Iter<'_, Value<'a>>> {
        self.keys().zip(self.values())
    }
    pub fn contains_key(&self, key: &Value<'a>) -> bool {
        self.position(key).is_some()
    }
    pub(super) fn position(&self, key: &Value<'a>) -> Option<usize> {
        self.key_slice().binary_search(key).ok()
    }
    pub(super) fn integer_position(&self, key: i64) -> Option<usize> {
        if self.dense_base != NOT_DENSE {
            return key
                .checked_sub(i64::from(self.dense_base))
                .and_then(|v| usize::try_from(v).ok())
                .filter(|v| *v < self.value_slice().len());
        }
        self.position(&Value::Int(key))
    }
    pub(super) fn from_key_set(
        arena: &'a ArenaStorage,
        keys: &ValueSet<'a>,
        values: &[Value<'a>],
    ) -> Self {
        debug_assert_eq!(values.len(), keys.len());
        debug_assert!(std::ptr::eq(keys.arena(), arena));
        let interned = keys.interned();
        Self {
            dense_base: dense_base(interned.as_slice()),
            keys: interned,
            values: arena.values_from_slice(values),
        }
    }
    pub(super) fn with_values(&self, values: &[Value<'a>]) -> Self {
        debug_assert_eq!(values.len(), self.len());
        Self {
            dense_base: self.dense_base,
            keys: self.keys,
            values: self.arena().values_from_slice(values),
        }
    }
    pub(super) fn value_at(&self, index: usize) -> &Value<'a> {
        &self.value_slice()[index]
    }
    pub fn get(&self, key: &Value<'a>) -> Option<&Value<'a>> {
        self.position(key).map(|index| self.value_at(index))
    }
    pub fn insert(&mut self, key: Value<'a>, value: Value<'a>) -> Option<Value<'a>> {
        let (old_keys, old_values) = (self.key_slice(), self.value_slice());
        let arena = self.arena();
        match old_keys.binary_search(&key) {
            Ok(index) => {
                let mut values = ValueBuf::new();
                values.extend_from_slice(old_values);
                let old = std::mem::replace(&mut values.as_mut_slice()[index], value);
                self.values = arena.values_from_slice(values.as_slice());
                Some(old)
            }
            Err(index) => {
                let mut keys = ValueBuf::new();
                let mut values = ValueBuf::new();
                keys.extend_from_slice(&old_keys[..index]);
                keys.push(key);
                keys.extend_from_slice(&old_keys[index..]);
                values.extend_from_slice(&old_values[..index]);
                values.push(value);
                values.extend_from_slice(&old_values[index..]);
                self.dense_base = dense_base(keys.as_slice());
                self.keys = arena.values_from_slice(keys.as_slice());
                self.values = arena.values_from_slice(values.as_slice());
                None
            }
        }
    }
}

impl<'a> std::ops::Index<&Value<'a>> for ValueMap<'a> {
    type Output = Value<'a>;
    fn index(&self, key: &Value<'a>) -> &Value<'a> {
        self.get(key).expect("map lookup key is absent")
    }
}

impl<'a> ValueMap<'a> {
    pub fn new(
        arena: &'a ArenaStorage,
        items: impl IntoIterator<Item = (Value<'a>, Value<'a>)>,
    ) -> Self {
        let mut pairs: Vec<_> = items.into_iter().collect();
        if !pairs.windows(2).all(|p| p[0].0 < p[1].0) {
            pairs.sort_by(|a, b| a.0.cmp(&b.0));
            pairs.dedup_by(|a, b| {
                if a.0 == b.0 {
                    b.1 = a.1;
                    true
                } else {
                    false
                }
            });
        }
        let (keys, values): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
        Self {
            dense_base: dense_base(&keys),
            keys: arena.values(keys),
            values: arena.values(values),
        }
    }
    pub fn empty(arena: &'a ArenaStorage) -> Self {
        Self::new(arena, [])
    }
}

impl<'a> PartialOrd for ValueMap<'a> {
    fn partial_cmp(&self, other: &Self) -> Option<CmpOrdering> {
        Some(self.cmp(other))
    }
}
impl<'a> Ord for ValueMap<'a> {
    fn cmp(&self, other: &Self) -> CmpOrdering {
        self.iter().cmp(other.iter())
    }
}
impl<'a> Hash for ValueMap<'a> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let (keys, values) = (self.keys, self.values);
        keys.hash(state);
        values.hash(state);
    }
}
impl<'a> std::fmt::Debug for ValueMap<'a> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

pub(super) trait CollectMap<'a>: Iterator<Item = (Value<'a>, Value<'a>)> + Sized {
    fn collect_map(self, arena: &'a ArenaStorage) -> ValueMap<'a> {
        ValueMap::new(arena, self)
    }
}
impl<'a, T: Iterator<Item = (Value<'a>, Value<'a>)>> CollectMap<'a> for T {}

#[cfg(test)]
mod tests {
    use super::*;
    fn int<'a>(n: i64) -> Value<'a> {
        Value::Int(n)
    }
    #[test]
    fn map_order_duplicates_and_copy_on_write_match_tree_maps() {
        let pairs = [
            (int(2), int(4)),
            (int(1), int(3)),
            (int(2), int(5)),
            (int(2), int(6)),
        ];
        let arena = ValueArena::default();
        let tree: BTreeMap<_, _> = pairs.into_iter().collect();
        let mut map = ValueMap::new(&arena, pairs);
        assert_eq!(
            map.iter().collect::<Vec<_>>(),
            tree.iter().collect::<Vec<_>>()
        );
        let original = map;
        assert_eq!(map.insert(int(2), int(9)), Some(int(6)));
        assert_eq!(original.get(&int(2)), Some(&int(6)));
        assert!(std::ptr::eq(
            map.key_slice().as_ptr(),
            original.key_slice().as_ptr()
        ));
        map.insert(int(0), int(7));
        assert_eq!(
            map.keys().cloned().collect::<Vec<_>>(),
            vec![int(0), int(1), int(2)]
        );
        let a = ValueMap::new(&arena, [(int(1), int(9)), (int(2), int(0))]);
        let b = ValueMap::new(&arena, [(int(1), int(0)), (int(3), int(0))]);
        assert!(a > b);
    }

    #[test]
    fn integer_position_matches_the_search_on_dense_sparse_and_far_keys() {
        let arena = ValueArena::default();
        for keys in [
            vec![],
            vec![1, 2, 3],
            vec![-1, 0, 1],
            vec![1, 3, 4],
            vec![i64::from(i32::MAX) + 1, i64::from(i32::MAX) + 2],
            vec![i64::from(i32::MIN), i64::from(i32::MIN) + 1],
            vec![i64::MAX - 1, i64::MAX],
            vec![i64::MIN, i64::MAX],
        ] {
            let map = ValueMap::new(&arena, keys.iter().map(|k| (int(*k), int(0))));
            for key in keys.iter().copied().chain([0, 2, 5, i64::MIN, i64::MAX]) {
                assert_eq!(map.integer_position(key), map.position(&int(key)));
            }
        }
    }

    #[test]
    fn insert_keeps_integer_positions_right() {
        let arena = ValueArena::default();
        let mut map = ValueMap::new(&arena, [(int(1), int(0)), (int(3), int(0))]);
        map.insert(int(2), int(0));
        assert_eq!(map.integer_position(3), Some(2));
        map.insert(int(9), int(0));
        assert_eq!(map.integer_position(9), Some(3));
        assert_eq!(map.integer_position(4), None);
    }
}
