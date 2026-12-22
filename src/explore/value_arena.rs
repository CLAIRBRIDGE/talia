use super::*;
use crate::explore::worker_panic::LockAny;
use std::ptr::NonNull;

mod collect;
mod front;
pub(super) use front::parked_front_bytes;
mod identity;
mod intern;
#[cfg(test)]
mod parked_tests;
#[cfg(feature = "gc-poison")]
mod poison;
mod value_buf;

#[cfg(test)]
pub(super) use parked_tests::retain_test_shard_capacity;

pub(super) use value_buf::ValueBuf;

const SHARDS: usize = 64;
static NEXT_ARENA: AtomicU64 = AtomicU64::new(0);

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
enum Kind {
    Values = 0,
    Strings = 1,
    Symbols = 2,
}

fn content_hash<T: Hash>(values: &[T], kind: Kind) -> u64 {
    #[cfg(feature = "native")]
    let mut hasher = rustc_hash::FxHasher::default();
    #[cfg(not(feature = "native"))]
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    (kind as u8).hash(&mut hasher);
    values.hash(&mut hasher);
    hasher.finish()
}

struct Allocation {
    pointer: NonNull<u8>,
    kind: Kind,
}

// Allocations contain immutable Send + Sync elements. Managed collection only
// removes unreachable allocations while workers are idle. Public arenas retain
// all allocations until owner drop, preserving every external borrowed handle.
unsafe impl Send for Allocation {}
unsafe impl Sync for Allocation {}

impl Allocation {
    fn header(&self) -> &Interned<()> {
        // SAFETY: `pointer` is a live `Interned<T>` for the T named by `kind`.
        // `Interned` is repr(C) and every field before `items` is independent
        // of T, so those offsets are the same for every T.
        unsafe { self.pointer.cast::<Interned<()>>().as_ref() }
    }

    fn layout(&self) -> std::alloc::Layout {
        let length = self.header().length;
        match self.kind {
            Kind::Values => interned_layout::<Value<'static>>(length),
            Kind::Strings => interned_layout::<u8>(length),
            Kind::Symbols => interned_layout::<SymbolId>(length),
        }
    }

    fn accounted_bytes(layout: std::alloc::Layout) -> usize {
        layout.size() + std::mem::size_of::<Allocation>() + 48
    }
}

impl Drop for Allocation {
    fn drop(&mut self) {
        #[cfg(feature = "gc-poison")]
        if self.header().mark.load(Ordering::Relaxed) == poison::POISON_MARK {
            return;
        }
        let layout = self.layout();
        // SAFETY: intern_hashed allocated `pointer` with exactly this layout.
        unsafe { std::alloc::dealloc(self.pointer.as_ptr(), layout) }
    }
}

#[repr(C)]
struct Interned<T> {
    mark: AtomicU64,
    owner: *const ArenaStorage,
    digest: u64,
    length: usize,
    items: [T; 0],
}

fn interned_layout<T>(length: usize) -> std::alloc::Layout {
    let payload = std::alloc::Layout::array::<T>(length).unwrap();
    let (layout, offset) = std::alloc::Layout::new::<Interned<T>>()
        .extend(payload)
        .unwrap();
    debug_assert_eq!(offset, std::mem::offset_of!(Interned<T>, items));
    layout.pad_to_align()
}

#[expect(
    clippy::box_collection,
    reason = "Keep the common singleton bucket small; only collision buckets allocate the vector header"
)]
enum Bucket {
    One(Allocation),
    Many(Box<Vec<Allocation>>),
}
impl Bucket {
    #[inline]
    fn as_slice(&self) -> &[Allocation] {
        match self {
            Bucket::One(allocation) => std::slice::from_ref(allocation),
            Bucket::Many(allocations) => allocations,
        }
    }
    fn collision_bytes(&self) -> usize {
        match self {
            Bucket::One(_) => 0,
            Bucket::Many(allocations) => std::mem::size_of::<Vec<Allocation>>()
                .saturating_add(memory::vec_bytes(allocations)),
        }
    }

    fn push(&mut self, allocation: Allocation) {
        let empty = Bucket::Many(Box::default());
        match std::mem::replace(self, empty) {
            Bucket::One(first) => *self = Bucket::Many(Box::new(vec![first, allocation])),
            Bucket::Many(mut allocations) => {
                allocations.push(allocation);
                *self = Bucket::Many(allocations);
            }
        }
    }
}

#[derive(Default)]
struct Shard {
    buckets: HashMap<u64, Bucket>,
    bucket_capacity: usize,
    payload_bytes: usize,
}

pub struct ValueArena {
    storage: std::sync::Arc<ArenaStorage>,
}
impl Default for ValueArena {
    fn default() -> Self {
        Self {
            storage: std::sync::Arc::new(ArenaStorage::new()),
        }
    }
}
impl ValueArena {
    fn storage_mut(&mut self) -> &mut ArenaStorage {
        std::sync::Arc::get_mut(&mut self.storage).expect("the arena owns its storage alone")
    }

    pub(super) fn set_constructor_cache_enabled(&mut self, enabled: bool) {
        self.storage_mut().constructor_cache_enabled = enabled;
    }
}
impl std::ops::Deref for ValueArena {
    type Target = ArenaStorage;
    fn deref(&self) -> &ArenaStorage {
        &self.storage
    }
}

pub struct ArenaStorage {
    shards: [Mutex<Shard>; SHARDS],
    bytes: std::sync::atomic::AtomicUsize,
    epoch: AtomicU64,
    #[cfg(feature = "gc-poison")]
    poison: poison::Poison,
    pub(super) constructor_cache_enabled: bool,
    intern_front_enabled: bool,
    id: u64,
}

impl ArenaStorage {
    fn new() -> Self {
        Self {
            shards: std::array::from_fn(|_| Mutex::new(Shard::default())),
            bytes: std::sync::atomic::AtomicUsize::new(std::mem::size_of::<Self>()),
            epoch: AtomicU64::new(0),
            #[cfg(feature = "gc-poison")]
            poison: poison::Poison::default(),
            constructor_cache_enabled: true,
            intern_front_enabled: true,
            id: NEXT_ARENA.fetch_add(1, Ordering::Relaxed),
        }
    }
}

impl ArenaStorage {
    pub fn values<'a>(&'a self, values: Vec<Value<'a>>) -> ArenaSlice<'a, Value<'a>> {
        if values.iter().all(|value| self.owns(value)) {
            return self.intern(&values, Kind::Values);
        }
        let values: Vec<_> = values.into_iter().map(|value| self.adopt(value)).collect();
        self.intern(&values, Kind::Values)
    }

    pub(in crate::explore) fn owns(&self, value: &Value<'_>) -> bool {
        match value {
            Value::String(s) => std::ptr::eq(s.0.arena(), self),
            Value::Record(_, v) | Value::Tuple(v) | Value::List(v) => std::ptr::eq(v.arena(), self),
            Value::Message(_, name, v) => {
                self.constructor_cache_enabled
                    && std::ptr::eq(name.0.arena(), self)
                    && std::ptr::eq(v.arena(), self)
            }
            Value::Set(v) => std::ptr::eq(v.arena(), self),
            Value::Map(v) => std::ptr::eq(v.arena(), self),
            Value::Function(FunctionValue::Lambda(v, _)) => std::ptr::eq(v.arena(), self),
            Value::Int(_)
            | Value::Bool(_)
            | Value::Enum(..)
            | Value::Function(FunctionValue::Named(..)) => true,
        }
    }

    fn adopt<'a>(&'a self, value: Value<'a>) -> Value<'a> {
        match value {
            Value::String(s) if std::ptr::eq(s.0.arena(), self) => value,
            Value::String(s) => Value::String(self.string(s.as_str())),
            Value::Record(id, v) => Value::Record(id, self.adopt_values(v)),
            Value::Message(id, name, v) => {
                let name = if self.constructor_cache_enabled && std::ptr::eq(name.0.arena(), self) {
                    name
                } else {
                    self.string(name.as_str())
                };
                Value::Message(id, name, self.adopt_values(v))
            }
            Value::Tuple(v) => Value::Tuple(self.adopt_values(v)),
            Value::List(v) => Value::List(self.adopt_values(v)),
            Value::Set(v) if std::ptr::eq(v.arena(), self) => value,
            Value::Set(v) => Value::Set(ValueSet::new(self, v.iter().copied())),
            Value::Map(v) if std::ptr::eq(v.arena(), self) => value,
            Value::Map(v) => Value::Map(ValueMap::new(self, v.iter().map(|(k, v)| (*k, *v)))),
            Value::Function(FunctionValue::Lambda(v, lambda)) => {
                Value::Function(FunctionValue::Lambda(self.adopt_values(v), lambda))
            }
            Value::Int(_)
            | Value::Bool(_)
            | Value::Enum(..)
            | Value::Function(FunctionValue::Named(..)) => value,
        }
    }

    fn adopt_values<'a>(&'a self, values: ArenaSlice<'a, Value<'a>>) -> ArenaSlice<'a, Value<'a>> {
        if std::ptr::eq(values.arena(), self) {
            values
        } else {
            self.values_from_slice(&values)
        }
    }

    pub fn string<'a>(&'a self, value: &str) -> ArenaString<'a> {
        ArenaString(self.intern(value.as_bytes(), Kind::Strings))
    }

    pub fn symbols<'a>(&'a self, values: &[SymbolId]) -> ArenaSlice<'a, SymbolId> {
        self.intern(values, Kind::Symbols)
    }

    pub fn allocated_bytes(&self) -> usize {
        self.bytes.load(Ordering::Relaxed)
    }

    pub(super) fn parked_bytes(&self) -> usize {
        let owner = memory::shared_allocation_bytes(
            std::mem::size_of::<Self>(),
            std::mem::align_of::<Self>(),
        );
        self.shards.iter().fold(owner, |bytes, shard| {
            let shard = shard.lock_any();
            bytes.saturating_add(shard.payload_bytes).saturating_add(
                visited::hash_capacity_charge::<(u64, Bucket)>(shard.bucket_capacity),
            )
        })
    }
}

#[cfg(test)]
pub(super) fn layout_sizes() -> (usize, usize, usize) {
    (
        std::mem::size_of::<Interned<Value<'static>>>(),
        std::mem::size_of::<Bucket>(),
        std::mem::size_of::<Allocation>(),
    )
}

pub struct ArenaSlice<'a, T>(NonNull<Interned<T>>, std::marker::PhantomData<&'a [T]>);
// A handle reads only immutable elements and immutable header fields; `mark`
// is atomic and the owner pointer is only followed under a borrow of the owner.
unsafe impl<T: Send + Sync> Send for ArenaSlice<'_, T> {}
unsafe impl<T: Send + Sync> Sync for ArenaSlice<'_, T> {}
impl<T> Copy for ArenaSlice<'_, T> {}
impl<T> Clone for ArenaSlice<'_, T> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<T> std::ops::Deref for ArenaSlice<'_, T> {
    type Target = [T];
    #[inline]
    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}
impl<T: std::fmt::Debug> std::fmt::Debug for ArenaSlice<'_, T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_slice().fmt(f)
    }
}
impl<T: PartialEq> PartialEq for ArenaSlice<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0 || self.as_slice() == other.as_slice()
    }
}
impl<T: Eq> Eq for ArenaSlice<'_, T> {}
impl<T: Ord> Ord for ArenaSlice<'_, T> {
    fn cmp(&self, other: &Self) -> CmpOrdering {
        if self.0 == other.0 {
            CmpOrdering::Equal
        } else {
            self.as_slice().cmp(other.as_slice())
        }
    }
}
impl<T: Ord> PartialOrd for ArenaSlice<'_, T> {
    fn partial_cmp(&self, other: &Self) -> Option<CmpOrdering> {
        Some(self.cmp(other))
    }
}
impl<T: Hash> Hash for ArenaSlice<'_, T> {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.header().digest.hash(h)
    }
}
impl<'a, 'b, T> IntoIterator for &'b ArenaSlice<'a, T> {
    type Item = &'b T;
    type IntoIter = std::slice::Iter<'b, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter()
    }
}
impl<'a, T> ArenaSlice<'a, T> {
    /// # Safety
    /// `pointer` must be an `Interned<T>` that `intern_hashed` wrote, retained
    /// by its arena for all of `'a`.
    #[inline]
    unsafe fn from_raw(pointer: NonNull<Interned<T>>) -> Self {
        Self(pointer, std::marker::PhantomData)
    }

    #[inline]
    #[track_caller]
    fn header(&self) -> &'a Interned<T> {
        #[cfg(feature = "gc-poison")]
        self.check_not_collected();
        // SAFETY: from_raw requires a written header that outlives 'a.
        unsafe { self.0.as_ref() }
    }

    #[inline]
    #[track_caller]
    pub(super) fn as_slice(&self) -> &'a [T] {
        #[cfg(feature = "gc-poison")]
        self.check_not_collected();
        let header = self.0.as_ptr();
        // SAFETY: from_raw requires a header written by intern_hashed, followed
        // in one allocation by `length` initialized immutable elements. The
        // pointer has the provenance of the whole allocation, and `items` is
        // aligned for T even when `length` is zero.
        unsafe { std::slice::from_raw_parts((&raw const (*header).items).cast(), (*header).length) }
    }

    #[inline]
    pub(super) fn identity(&self) -> usize {
        self.0.as_ptr() as usize
    }

    pub(super) fn arena(&self) -> &'a ArenaStorage {
        // SAFETY: every handle borrows the arena that owns its Interned header.
        unsafe { &*self.header().owner }
    }
}
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ArenaString<'a>(ArenaSlice<'a, u8>);
impl ArenaString<'_> {
    pub fn as_str(&self) -> &str {
        unsafe { std::str::from_utf8_unchecked(&self.0) }
    }
}
impl std::ops::Deref for ArenaString<'_> {
    type Target = str;
    fn deref(&self) -> &str {
        self.as_str()
    }
}
impl std::fmt::Display for ArenaString<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_str().fmt(f)
    }
}
impl std::fmt::Debug for ArenaString<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(self.as_str(), f)
    }
}
