use super::*;
use crate::explore::worker_panic::LockAny;
use std::cell::RefCell;
use std::ops::{Deref, DerefMut};
use std::sync::atomic::AtomicUsize;

thread_local! {
    #[expect(clippy::vec_box, reason = "CacheLease takes and returns the same box, which parked memory accounting already charges")]
    static CACHES: RefCell<Vec<Box<EvalCache<'static>>>> = const { RefCell::new(Vec::new()) };
}

thread_local! {
    static WORKERS: RefCell<Vec<(usize, *const ())>> = const { RefCell::new(Vec::new()) };
}

#[path = "eval_cache_parked.rs"]
mod parked;

pub(super) struct WorkerCaches<T> {
    pool: Mutex<Vec<(Box<RefCell<T>>, usize)>>,
    fallback: Mutex<T>,
    active: AtomicUsize,
    heap: std::sync::OnceLock<fn(&T) -> usize>,
    pooled: AtomicUsize,
    slots: AtomicUsize,
    fallback_dirty: std::sync::atomic::AtomicBool,
    fallback_heap: AtomicUsize,
}
impl<T: Default> Default for WorkerCaches<T> {
    fn default() -> Self {
        crate::ledger_scope!(ActionCache);
        Self {
            pool: Mutex::new(Vec::new()),
            fallback: Mutex::new(T::default()),
            active: AtomicUsize::new(0),
            heap: std::sync::OnceLock::new(),
            pooled: AtomicUsize::new(0),
            slots: AtomicUsize::new(0),
            fallback_dirty: std::sync::atomic::AtomicBool::new(true),
            fallback_heap: AtomicUsize::new(0),
        }
    }
}
impl<T> WorkerCaches<T> {
    pub(super) fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        let owner = self as *const Self as usize;
        let pointer = WORKERS.with(|workers| {
            workers
                .borrow()
                .iter()
                .find(|(id, _)| *id == owner)
                .map(|(_, p)| *p)
        });
        if let Some(pointer) = pointer {
            // SAFETY: enter() registers a stable Box<RefCell<T>> owned by a
            // non-Send lease borrowing this owner. Drop unregisters it before
            // returning the Box. RefCell enforces exclusive callback access;
            // the callback cannot return a reference borrowed from this cell.
            let cell = unsafe { &*pointer.cast::<RefCell<T>>() };
            f(&mut cell.borrow_mut())
        } else {
            self.fallback_dirty
                .store(true, std::sync::atomic::Ordering::Relaxed);
            f(&mut self.fallback.lock_any())
        }
    }

    pub(super) fn parked_bytes(&self, heap: fn(&T) -> usize) -> usize {
        debug_assert_eq!(self.active.load(Ordering::Relaxed), 0);
        if visited::resident_charge_on() {
            let pool = self.pool.lock_any();
            return heap(&self.fallback.lock_any())
                .saturating_add(Self::slot_bytes(&pool))
                .saturating_add(pool.iter().fold(0usize, |sum, (cache, _)| {
                    sum.saturating_add(Self::pooled_bytes(heap, cache))
                }));
        }
        if self.heap.set(heap).is_ok() {
            let mut pool = self.pool.lock_any();
            let mut total = 0usize;
            for (cache, recorded) in pool.iter_mut() {
                *recorded = Self::pooled_bytes(heap, cache);
                total = total.saturating_add(*recorded);
            }
            self.pooled.store(total, Ordering::Relaxed);
            self.slots.store(Self::slot_bytes(&pool), Ordering::Relaxed);
        }
        if self
            .fallback_dirty
            .swap(false, std::sync::atomic::Ordering::Relaxed)
        {
            self.fallback_heap
                .store(heap(&self.fallback.lock_any()), Ordering::Relaxed);
        }
        self.fallback_heap
            .load(Ordering::Relaxed)
            .saturating_add(self.slots.load(Ordering::Relaxed))
            .saturating_add(self.pooled.load(Ordering::Relaxed))
    }

    fn pooled_bytes(heap: fn(&T) -> usize, cache: &RefCell<T>) -> usize {
        std::mem::size_of::<RefCell<T>>().saturating_add(heap(&cache.borrow()))
    }

    fn slot_bytes(pool: &Vec<(Box<RefCell<T>>, usize)>) -> usize {
        pool.capacity()
            .saturating_mul(std::mem::size_of::<Box<RefCell<T>>>())
    }

    #[cfg(test)]
    pub(super) fn parked_bytes_walk(&self, heap: fn(&T) -> usize) -> usize {
        let fallback = heap(&self.fallback.lock_any());
        let pool = self.pool.lock_any();
        let slots = pool
            .capacity()
            .saturating_mul(std::mem::size_of::<Box<RefCell<T>>>());
        pool.iter()
            .fold(fallback.saturating_add(slots), |sum, (cache, _)| {
                sum.saturating_add(Self::pooled_bytes(heap, cache))
            })
    }

    #[cfg(test)]
    pub(super) fn lock(&self) -> std::sync::LockResult<std::sync::MutexGuard<'_, T>> {
        self.fallback.lock()
    }
}
impl<T: Default> WorkerCaches<T> {
    pub(super) fn scope<R>(&self, f: impl FnOnce() -> R) -> R {
        let _lease = self.enter();
        f()
    }

    fn enter(&self) -> WorkerLease<'_, T> {
        let cache = match self.pool.lock_any().pop() {
            Some((cache, recorded)) => {
                self.pooled.fetch_sub(recorded, Ordering::Relaxed);
                cache
            }
            None => Box::default(),
        };
        let owner = self as *const Self as usize;
        WORKERS.with(|workers| {
            let mut workers = workers.borrow_mut();
            assert!(!workers.iter().any(|(id, _)| *id == owner));
            workers.push((owner, (&*cache as *const RefCell<T>).cast()));
        });
        self.active.fetch_add(1, Ordering::Relaxed);
        WorkerLease {
            owner: self,
            cache: Some(cache),
            _thread: std::marker::PhantomData,
        }
    }

    pub(super) fn clear(&self) {
        crate::ledger_scope!(ActionCache);
        assert_eq!(
            self.active.load(Ordering::Relaxed),
            0,
            "cache clear requires returned worker leases"
        );
        *self.fallback.lock_any() = T::default();
        let mut pool = self.pool.lock_any();
        let mut total = 0usize;
        for (cache, recorded) in pool.iter_mut() {
            *cache.get_mut() = T::default();
            if let Some(heap) = self.heap.get() {
                *recorded = Self::pooled_bytes(*heap, cache);
                total = total.saturating_add(*recorded);
            }
        }
        self.pooled.store(total, Ordering::Relaxed);
        self.fallback_dirty
            .store(true, std::sync::atomic::Ordering::Relaxed);
    }
}

struct WorkerLease<'a, T> {
    owner: &'a WorkerCaches<T>,
    cache: Option<Box<RefCell<T>>>,
    _thread: std::marker::PhantomData<std::rc::Rc<()>>,
}
impl<T> Drop for WorkerLease<'_, T> {
    fn drop(&mut self) {
        let owner = self.owner as *const WorkerCaches<T> as usize;
        WORKERS.with(|workers| workers.borrow_mut().retain(|(id, _)| *id != owner));
        let cache = self.cache.take().unwrap();
        let recorded = self
            .owner
            .heap
            .get()
            .map_or(0, |heap| WorkerCaches::<T>::pooled_bytes(*heap, &cache));
        let mut pool = self.owner.pool.lock_any();
        pool.push((cache, recorded));
        self.owner.pooled.fetch_add(recorded, Ordering::Relaxed);
        self.owner
            .slots
            .store(WorkerCaches::<T>::slot_bytes(&pool), Ordering::Relaxed);
        drop(pool);
        self.owner.active.fetch_sub(1, Ordering::Relaxed);
    }
}

pub(super) struct CacheLease<'a>(Option<Box<EvalCache<'a>>>);
impl<'a> CacheLease<'a> {
    pub fn new() -> Self {
        let cache: Box<EvalCache<'a>> =
            CACHES.with(|pool| pool.borrow_mut().pop().unwrap_or_default());
        Self(Some(cache))
    }
}
impl<'a> Deref for CacheLease<'a> {
    type Target = EvalCache<'a>;
    fn deref(&self) -> &EvalCache<'a> {
        self.0.as_ref().unwrap()
    }
}
impl<'a> DerefMut for CacheLease<'a> {
    fn deref_mut(&mut self) -> &mut EvalCache<'a> {
        self.0.as_mut().unwrap()
    }
}
impl<'a> Drop for CacheLease<'a> {
    fn drop(&mut self) {
        let mut cache = self.0.take().unwrap();
        cache.values.clear();
        cache.validations.clear();
        cache.measures.clear();
        cache.ordering.clear();
        cache.recursion_depth = 0;
        cache.expression_depth = 0;
        // SAFETY: all value-bearing entries have been cleared above. Only
        // empty allocation buffers survive in TLS; no arena borrow escapes.
        let cache: Box<EvalCache<'static>> = unsafe { std::mem::transmute(cache) };
        CACHES.with(|pool| pool.borrow_mut().push(cache));
    }
}

pub(super) fn parked_thread_bytes() -> usize {
    let caches = CACHES.with_borrow(|pool| {
        pool.iter().fold(memory::vec_bytes(pool), |bytes, cache| {
            debug_assert!(cache.values.is_empty() && cache.validations.is_empty());
            bytes
                .saturating_add(std::mem::size_of_val(&**cache))
                .saturating_add(
                    visited::hash_capacity_charge::<(EvalCacheKey<'_>, Value<'_>)>(
                        cache.values.capacity(),
                    ),
                )
                .saturating_add(visited::hash_capacity_charge::<(SymbolId, Value<'_>)>(
                    cache.validations.capacity(),
                ))
                .saturating_add(memory::vec_bytes(&cache.measures))
                .saturating_add(cache.ordering.parked_bytes())
        })
    });
    caches.saturating_add(WORKERS.with_borrow(memory::vec_bytes))
}

pub(super) fn release_thread_caches() {
    CACHES.with(|pool| pool.borrow_mut().clear());
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn worker_caches_clear_values_from_every_worker() {
        let caches = WorkerCaches::<Vec<i32>>::default();
        let barrier = std::sync::Barrier::new(3);
        std::thread::scope(|scope| {
            for value in 1..=2 {
                let caches = &caches;
                let barrier = &barrier;
                scope.spawn(move || {
                    caches.lock().unwrap().push(value);
                    barrier.wait();
                    barrier.wait();
                    assert!(caches.lock().unwrap().is_empty());
                });
            }
            barrier.wait();
            caches.clear();
            barrier.wait();
        });
    }

    #[test]
    fn parked_bytes_is_the_walk_after_parks_returns_growth_and_clears() {
        fn heap(v: &Vec<u8>) -> usize {
            v.capacity()
        }
        let caches = WorkerCaches::<Vec<u8>>::default();
        let same = |when: &str| {
            assert_eq!(
                caches.parked_bytes(heap),
                caches.parked_bytes_walk(heap),
                "{when}"
            );
        };
        caches.scope(|| caches.with(|v| v.reserve(300)));
        same("first call after one return");
        caches.scope(|| caches.with(|v| v.reserve(5000)));
        same("growth");
        std::thread::scope(|scope| {
            for n in [100usize, 700] {
                let caches = &caches;
                scope.spawn(move || caches.scope(|| caches.with(|v| v.reserve(n))));
            }
        });
        same("two threads");
        caches.with(|v| v.reserve(900));
        same("fallback");
        caches.clear();
        same("after clear");
        caches.scope(|| caches.with(|v| v.reserve(64)));
        same("after clear and use");
    }

    #[test]
    fn nested_cache_leases_are_isolated_and_clear_captures() {
        let key = EvalCacheKey {
            symbol: SymbolId(0),
            arguments: vec![Value::Int(1)],
            captures: vec![(SymbolId(2), Value::Int(3))],
        };
        let mut outer = CacheLease::new();
        outer.values.insert(key.clone(), Value::Int(4));
        {
            let mut inner = CacheLease::new();
            assert!(inner.values.is_empty());
            inner.values.insert(key.clone(), Value::Int(5));
            inner.recursion_depth = 3;
        }
        let recycled = CacheLease::new();
        assert!(recycled.values.is_empty());
        assert_eq!(recycled.recursion_depth, 0);
        assert_eq!(outer.values.get(&key), Some(&Value::Int(4)));
    }

    #[test]
    fn parked_nested_leases_keep_empty_table_buckets_boxes_and_measure_buffers() {
        use std::mem::size_of;
        std::thread::spawn(|| {
            assert_eq!(parked_thread_bytes(), 0);
            let mut outer = CacheLease::new();
            outer.values.reserve(1000);
            outer.validations.reserve(2000);
            outer.measures.reserve_exact(3000);
            let inner = CacheLease::new();
            let vc = outer.values.capacity();
            let sc = outer.validations.capacity();
            let mc = outer.measures.capacity();
            drop(inner);
            drop(outer);
            let pool = CACHES.with_borrow(|pool| pool.capacity());
            let slots = pool * size_of::<Box<EvalCache<'_>>>();
            let mut lower =
                slots + 2 * size_of::<EvalCache<'_>>() + mc * size_of::<(SymbolId, Option<i64>)>();
            lower += vc * 8 / 7 * (size_of::<(EvalCacheKey<'_>, Value<'_>)>() + 1) + 16;
            lower += sc * 8 / 7 * (size_of::<(SymbolId, Value<'_>)>() + 1) + 16;
            assert!(parked_thread_bytes() >= lower);
            release_thread_caches();
            assert_eq!(parked_thread_bytes(), slots);
        })
        .join()
        .unwrap();
    }

    #[test]
    fn released_thread_caches_do_not_keep_a_large_capacity() {
        {
            let mut large = CacheLease::new();
            for symbol in 0..10_000 {
                let key = EvalCacheKey {
                    symbol: SymbolId(symbol),
                    arguments: vec![],
                    captures: vec![],
                };
                large.values.insert(key, Value::Int(1));
            }
        }
        assert!(CacheLease::new().values.capacity() >= 10_000);
        release_thread_caches();
        assert_eq!(CacheLease::new().values.capacity(), 0);
    }
}
