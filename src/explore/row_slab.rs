use super::EncodedState;
use std::cell::{Cell, RefCell};
use std::ptr::NonNull;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

pub(super) const SLAB_BYTES: usize = 256 << 10;
const HEADER_BYTES: usize = 64;
const MAX_SLAB_ROW: usize = SLAB_BYTES / 16;
const SLAB_KIND: usize = 1 << (usize::BITS - 1);
const MEMO: usize = 4;

const AVAILABLE: bool = cfg!(all(feature = "native", unix, not(target_arch = "wasm32")));

static ENABLED: AtomicBool = AtomicBool::new(AVAILABLE);
static MAP_FAILED: AtomicBool = AtomicBool::new(false);
static MAPPED: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);
static UNMAP_FAILED: AtomicUsize = AtomicUsize::new(0);

pub(super) struct RowBlock {
    ptr: NonNull<u8>,
    len_kind: usize,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<RowBlock>() == 16);

// SAFETY: a row's bytes never change after it is made, and its block is held by an atomic
// count (the slab's, or the `Arc`'s), as for `Arc<[u8]>`.
unsafe impl Send for RowBlock {}
unsafe impl Sync for RowBlock {}

impl RowBlock {
    pub(super) fn copy(bytes: &[u8]) -> Self {
        Self::from_arc(Arc::from(bytes))
    }

    pub(super) fn from_parts<'a>(len: usize, parts: impl IntoIterator<Item = &'a [u8]>) -> Self {
        let mut storage = Arc::<[u8]>::new_uninit_slice(len);
        let mut remaining = Arc::get_mut(&mut storage).expect("a new row has one owner");
        for part in parts {
            let (output, rest) = remaining.split_at_mut(part.len());
            for (byte, value) in output.iter_mut().zip(part) {
                byte.write(*value);
            }
            remaining = rest;
        }
        assert!(remaining.is_empty(), "the row parts fill the allocation");
        // SAFETY: the parts initialize every byte exactly once.
        Self::from_arc(unsafe { storage.assume_init() })
    }

    pub(super) fn tagged(tag: u8, bytes: &[u8]) -> Self {
        Self::from_arc(std::iter::once(tag).chain(bytes.iter().copied()).collect())
    }

    fn from_arc(bytes: Arc<[u8]>) -> Self {
        let len = bytes.len();
        let ptr = Arc::into_raw(bytes).cast::<u8>().cast_mut();
        Self {
            ptr: NonNull::new(ptr).expect("an Arc pointer"),
            len_kind: len,
        }
    }

    pub(super) fn in_a_slab(&self) -> bool {
        self.len_kind & SLAB_KIND != 0
    }

    pub(super) fn heap_len(&self) -> usize {
        if self.in_a_slab() { 0 } else { self.len() }
    }

    pub(super) fn parked_heap_bytes(&self) -> usize {
        if self.in_a_slab() {
            return 0;
        }
        self.len()
            .saturating_add(2 * std::mem::size_of::<usize>())
            .checked_next_multiple_of(std::mem::align_of::<usize>())
            .unwrap_or(usize::MAX)
    }

    pub(super) fn ptr_eq(&self, other: &Self) -> bool {
        self.ptr == other.ptr
    }

    fn as_arc_ptr(&self) -> *const [u8] {
        std::ptr::slice_from_raw_parts(self.ptr.as_ptr(), self.len())
    }

    pub(super) fn settled(&self) -> Self {
        let len = self.len();
        if self.in_a_slab() || len == 0 || len > MAX_SLAB_ROW || !enabled() {
            return self.clone();
        }
        THREAD
            .try_with(|thread| {
                let memo = thread.memo.borrow();
                if let Some((_, slab)) = memo.iter().flatten().find(|(heap, _)| heap.ptr_eq(self)) {
                    return Some(slab.clone());
                }
                drop(memo);
                let ptr = take(thread, len)?;
                // SAFETY: `take` gave `len` writable bytes that this thread alone owns; the
                // source is a live heap row of `len` bytes.
                unsafe { std::ptr::copy_nonoverlapping(self.ptr.as_ptr(), ptr.as_ptr(), len) };
                let slab = Self {
                    ptr,
                    len_kind: len | SLAB_KIND,
                };
                let at = thread.next.replace((thread.next.get() + 1) % MEMO);
                let old = thread.memo.borrow_mut()[at].replace((self.clone(), slab.clone()));
                drop(old);
                Some(slab)
            })
            .ok()
            .flatten()
            .unwrap_or_else(|| self.clone())
    }

    pub(super) fn on_heap(&self) -> Self {
        if self.in_a_slab() {
            Self::copy(self)
        } else {
            self.clone()
        }
    }
}

impl EncodedState {
    pub(super) fn slab_identity(&self) -> Option<usize> {
        match self {
            Self::Heap(bytes) | Self::Tail(bytes) if bytes.in_a_slab() => {
                Some((bytes.ptr.as_ptr() as usize) & !(SLAB_BYTES - 1))
            }
            _ => None,
        }
    }

    pub(super) fn settled(&self) -> Self {
        match self {
            Self::Heap(bytes) => Self::Heap(bytes.settled()),
            Self::Tail(bytes) => Self::Tail(bytes.settled()),
            Self::Inline { .. } => self.clone(),
        }
    }

    pub(super) fn slab_bytes(&self) -> usize {
        match self {
            Self::Heap(bytes) | Self::Tail(bytes) if bytes.in_a_slab() => bytes.len(),
            _ => 0,
        }
    }

    pub(super) fn on_heap(&self) -> Self {
        match self {
            Self::Heap(bytes) => Self::Heap(bytes.on_heap()),
            Self::Tail(bytes) => Self::Tail(bytes.on_heap()),
            Self::Inline { .. } => self.clone(),
        }
    }
}

impl std::ops::Deref for RowBlock {
    type Target = [u8];
    #[inline(always)]
    fn deref(&self) -> &[u8] {
        // SAFETY: the handle holds one count of its block, so the `len` bytes at `ptr` are
        // mapped (or allocated) and are not written again.
        unsafe { std::slice::from_raw_parts(self.ptr.as_ptr(), self.len_kind & !SLAB_KIND) }
    }
}

impl Clone for RowBlock {
    fn clone(&self) -> Self {
        if self.in_a_slab() {
            let old = header(self.ptr.as_ptr()).fetch_add(1, Ordering::Relaxed);
            if old > isize::MAX as usize {
                std::process::abort();
            }
        } else {
            // SAFETY: the pointer came from `Arc::into_raw`, and this handle keeps it alive.
            unsafe { Arc::increment_strong_count(self.as_arc_ptr()) };
        }
        Self {
            ptr: self.ptr,
            len_kind: self.len_kind,
        }
    }
}

impl Drop for RowBlock {
    fn drop(&mut self) {
        if self.in_a_slab() {
            release(slab_of(self.ptr.as_ptr()));
        } else {
            // SAFETY: the pointer came from `Arc::into_raw`; this handle owns one count.
            drop(unsafe { Arc::from_raw(self.as_arc_ptr()) });
        }
    }
}

impl std::fmt::Debug for RowBlock {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(&**self, formatter)
    }
}

fn enabled() -> bool {
    ENABLED.load(Ordering::Relaxed) && !MAP_FAILED.load(Ordering::Relaxed)
}

pub(super) fn set_enabled(enabled: bool) {
    ENABLED.store(AVAILABLE && enabled, Ordering::Relaxed);
    MAP_FAILED.store(false, Ordering::Relaxed);
}

pub(super) struct Search;

impl Search {
    pub(super) fn start(enabled: bool) -> Self {
        set_enabled(enabled);
        Self
    }
}

impl Drop for Search {
    fn drop(&mut self) {
        release_thread_slab();
    }
}

pub(crate) fn mapped_slabs() -> usize {
    MAPPED.load(Ordering::Relaxed)
}

pub(super) fn peak_slabs() -> usize {
    PEAK.load(Ordering::Relaxed)
}

#[cfg(test)]
pub(super) fn reset_peak() {
    PEAK.store(mapped_slabs(), Ordering::Relaxed);
}

pub(super) fn unmap_failures() -> usize {
    UNMAP_FAILED.load(Ordering::Relaxed)
}

pub(super) fn mapped_slab_bytes() -> usize {
    #[cfg(test)]
    if let Some(bytes) = test_pin::PINNED.with(std::cell::Cell::get) {
        return bytes;
    }
    mapped_slabs() * SLAB_BYTES
}

#[cfg(test)]
pub(super) mod test_pin {
    use std::cell::Cell;

    thread_local! {
        pub(super) static PINNED: Cell<Option<usize>> = const { Cell::new(None) };
    }

    pub(crate) struct Pin;

    pub(crate) fn pin(bytes: usize) -> Pin {
        PINNED.with(|pinned| pinned.set(Some(bytes)));
        Pin
    }

    impl Drop for Pin {
        fn drop(&mut self) {
            PINNED.with(|pinned| pinned.set(None));
        }
    }
}

pub(super) fn parked_thread_bytes() -> usize {
    THREAD
        .try_with(|thread| {
            thread
                .memo
                .borrow()
                .iter()
                .flatten()
                .fold(0usize, |sum, (heap, _)| {
                    sum.saturating_add(heap.parked_heap_bytes())
                })
        })
        .unwrap_or(0)
}

pub(crate) fn release_thread_slab() {
    let _ = THREAD.try_with(Thread::release);
}

struct Thread {
    base: Cell<*mut u8>,
    used: Cell<usize>,
    memo: RefCell<[Option<(RowBlock, RowBlock)>; MEMO]>,
    next: Cell<usize>,
}

impl Thread {
    fn close(&self) {
        let base = self.base.replace(std::ptr::null_mut());
        if !base.is_null() {
            release(base);
        }
    }

    fn release(&self) {
        let memo = std::mem::replace(&mut *self.memo.borrow_mut(), [const { None }; MEMO]);
        drop(memo);
        self.close();
    }
}

impl Drop for Thread {
    fn drop(&mut self) {
        self.release();
    }
}

thread_local! {
    static THREAD: Thread = const {
        Thread {
            base: Cell::new(std::ptr::null_mut()),
            used: Cell::new(0),
            memo: RefCell::new([const { None }; MEMO]),
            next: Cell::new(0),
        }
    };
}

fn take(thread: &Thread, len: usize) -> Option<NonNull<u8>> {
    let mut base = thread.base.get();
    let mut used = thread.used.get();
    if base.is_null() || used + len > SLAB_BYTES {
        thread.close();
        let Some(mapped) = map() else {
            if !MAP_FAILED.swap(true, Ordering::Relaxed) {
                crate::observe::engine_event(
                    "row_slab_map_failed",
                    || serde_json::json!({ "slabs": mapped_slabs() }),
                );
            }
            return None;
        };
        base = mapped;
        thread.base.set(base);
        used = HEADER_BYTES;
    }
    thread.used.set(used + len);
    #[cfg(feature = "counters")]
    // SAFETY: the header is 64 bytes at the slab start; only the thread that owns the open slab writes this word.
    unsafe {
        base.add(8).cast::<usize>().write(used + len);
        let rows = base.add(16).cast::<usize>();
        rows.write(rows.read() + 1);
    };
    header(base).fetch_add(1, Ordering::Relaxed);
    // SAFETY: `used + len <= SLAB_BYTES`, inside the mapping.
    NonNull::new(unsafe { base.add(used) })
}

fn slab_of(ptr: *const u8) -> *mut u8 {
    (ptr as usize & !(SLAB_BYTES - 1)) as *mut u8
}

fn header<'a>(ptr: *const u8) -> &'a AtomicUsize {
    // SAFETY: the caller holds a count of the slab of `ptr`, so its header is mapped. The
    // header is an `AtomicUsize` written by `map` at the slab's aligned start.
    unsafe { &*(slab_of(ptr) as *const AtomicUsize) }
}

fn release(base: *mut u8) {
    if header(base).fetch_sub(1, Ordering::Release) == 1 {
        std::sync::atomic::fence(Ordering::Acquire);
        #[cfg(feature = "counters")]
        super::ledger::slab_unmapped(base as usize);
        unmap(base, SLAB_BYTES);
        MAPPED.fetch_sub(1, Ordering::Relaxed);
    }
}

#[path = "row_slab_map.rs"]
mod mapping;
use mapping::{map, unmap};

#[cfg(test)]
#[path = "row_slab_tests.rs"]
mod tests;
