pub const PIPELINE_STACK_BYTES: usize = 512 * 1024 * 1024;

#[cfg(not(target_arch = "wasm32"))]
const IN_PROCESS_STACK_BYTES: usize = 256 * 1024 * 1024;

#[cfg(not(target_arch = "wasm32"))]
const RED_ZONE_BYTES: usize = 512 * 1024;
#[cfg(not(target_arch = "wasm32"))]
const SEGMENT_BYTES: usize = 8 * 1024 * 1024;

#[inline(always)]
pub fn maybe_grow<R>(callback: impl FnOnce() -> R) -> R {
    #[cfg(not(target_arch = "wasm32"))]
    {
        stacker::maybe_grow(RED_ZONE_BYTES, SEGMENT_BYTES, callback)
    }
    #[cfg(target_arch = "wasm32")]
    {
        callback()
    }
}

pub fn grow<R>(callback: impl FnOnce() -> R) -> R {
    #[cfg(not(target_arch = "wasm32"))]
    {
        stacker::grow(IN_PROCESS_STACK_BYTES, callback)
    }
    #[cfg(target_arch = "wasm32")]
    {
        callback()
    }
}
