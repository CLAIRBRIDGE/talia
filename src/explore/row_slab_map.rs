#[cfg(all(feature = "native", unix, not(target_arch = "wasm32")))]
use super::*;

#[cfg(all(feature = "native", unix, not(target_arch = "wasm32")))]
pub(super) fn map() -> Option<*mut u8> {
    let size = 2 * SLAB_BYTES;
    // SAFETY: a new private anonymous mapping; no other memory is touched. The parts outside
    // the aligned slab are unmapped at once; nothing points into them.
    unsafe {
        let raw = libc::mmap(
            std::ptr::null_mut(),
            size,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANON,
            -1,
            0,
        );
        if raw == libc::MAP_FAILED {
            return None;
        }
        let start = raw as usize;
        let base = (start + SLAB_BYTES - 1) & !(SLAB_BYTES - 1);
        let head = base - start;
        if head > 0 {
            unmap(raw.cast(), head);
        }
        let tail = size - head - SLAB_BYTES;
        if tail > 0 {
            unmap((base + SLAB_BYTES) as *mut u8, tail);
        }
        let base = base as *mut u8;
        base.cast::<AtomicUsize>().write(AtomicUsize::new(1));
        let mapped = MAPPED.fetch_add(1, Ordering::Relaxed) + 1;
        PEAK.fetch_max(mapped, Ordering::Relaxed);
        #[cfg(feature = "counters")]
        crate::explore::ledger::slab_mapped(base as usize);
        Some(base)
    }
}

#[cfg(not(all(feature = "native", unix, not(target_arch = "wasm32"))))]
pub(super) fn map() -> Option<*mut u8> {
    None
}

#[cfg(all(feature = "native", unix, not(target_arch = "wasm32")))]
pub(super) fn unmap(start: *mut u8, len: usize) {
    // SAFETY: a part of a mapping of `map` that nothing points into: the unaligned ends at
    // once, a slab when its count reached 0 (no row handle and no open slab).
    let result = unsafe { libc::munmap(start.cast(), len) };
    if result != 0 {
        UNMAP_FAILED.fetch_add(1, Ordering::Relaxed);
        debug_assert!(false, "munmap failed: {}", std::io::Error::last_os_error());
    }
}

#[cfg(not(all(feature = "native", unix, not(target_arch = "wasm32"))))]
pub(super) fn unmap(_: *mut u8, _: usize) {
    unreachable!("no slab is mapped on this platform")
}
