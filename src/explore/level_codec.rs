#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
use super::{HEADER_BYTES, ZSTD_MAGIC};

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
use zstd::zstd_safe::{self, CCtx, DCtx};

#[derive(Default)]
pub(super) struct Cpu {
    pub(super) total: Option<u64>,
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
impl Cpu {
    fn now() -> Option<u64> {
        #[cfg(all(feature = "native", target_os = "linux"))]
        {
            let mut time = libc::timespec {
                tv_sec: 0,
                tv_nsec: 0,
            };
            // The kernel writes one timespec; the pointer is valid for the call.
            if unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, &mut time) } == 0 {
                return Some(time.tv_sec as u64 * 1_000_000_000 + time.tv_nsec as u64);
            }
        }
        None
    }
    fn start(&self) -> Option<u64> {
        if crate::observe::engine_counters_on() || self.total.is_some() {
            Self::now()
        } else {
            None
        }
    }
    fn finish(&mut self, start: Option<u64>) {
        if let Some(start) = start
            && let Some(end) = Self::now()
        {
            *self.total.get_or_insert(0) += end.saturating_sub(start);
        }
    }
}

#[derive(Default)]
pub(super) struct Encoder {
    pub(super) enabled: bool,
    pub(super) cpu: Cpu,
    pub(super) compressed_blocks: usize,
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    context: Option<CCtx<'static>>,
    scratch: Vec<u8>,
}

impl Encoder {
    pub(super) fn owned_bytes(&self) -> usize {
        let bytes = self.scratch.capacity();
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        let bytes = bytes + self.context.as_ref().map_or(0, CCtx::sizeof);
        bytes
    }

    pub(super) fn encode(&mut self, _block: &mut Vec<u8>) -> Result<(), String> {
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        if self.enabled {
            let block = _block;
            let records = &block[HEADER_BYTES..];
            self.scratch.clear();
            self.scratch
                .try_reserve_exact(zstd_safe::compress_bound(records.len()))
                .map_err(|e| format!("cannot reserve native level compression buffer: {e}"))?;
            if self.context.is_none() {
                self.context = CCtx::try_create();
            }
            let context = self
                .context
                .as_mut()
                .ok_or("cannot allocate native level encoder")?;
            let start = self.cpu.start();
            let size = context
                .compress(&mut self.scratch, records, 1)
                .map_err(|e| {
                    format!(
                        "cannot compress native level block: {}",
                        zstd_safe::get_error_name(e)
                    )
                })?;
            self.cpu.finish(start);
            if size < records.len() {
                block.truncate(HEADER_BYTES);
                block[..4].copy_from_slice(ZSTD_MAGIC);
                block[16..20].copy_from_slice(&(size as u32).to_le_bytes());
                block.extend_from_slice(&self.scratch);
                self.compressed_blocks += 1;
            }
        }
        Ok(())
    }
}

#[derive(Default)]
pub(super) struct Decoder {
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    context: Option<DCtx<'static>>,
    scratch: Vec<u8>,
    pub(super) cpu: Cpu,
}

impl Drop for Decoder {
    fn drop(&mut self) {
        if let Some(ns) = self.cpu.total {
            crate::observe::engine_event(
                "level_file_decode",
                || serde_json::json!({"decompress_cpu_ns":ns}),
            );
        }
    }
}

impl Decoder {
    pub(super) fn owned_bytes(&self) -> usize {
        let bytes = self.scratch.capacity();
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        let bytes = bytes + self.context.as_ref().map_or(0, DCtx::sizeof);
        bytes
    }
    pub(super) fn decode(&mut self, frame: &[u8], expected: usize) -> Result<&[u8], &'static str> {
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        {
            if zstd_safe::get_frame_content_size(frame).ok() != Some(Some(expected as u64))
                || zstd_safe::find_frame_compressed_size(frame) != Ok(frame.len())
            {
                return Err("wrong zstd frame length");
            }
            self.scratch.clear();
            self.scratch
                .try_reserve_exact(expected)
                .map_err(|_| "cannot reserve decoded block")?;
            self.scratch.resize(expected, 0);
            if self.context.is_none() {
                self.context = DCtx::try_create();
            }
            let context = self
                .context
                .as_mut()
                .ok_or("cannot allocate native level decoder")?;
            let start = self.cpu.start();
            let size = context.decompress(&mut self.scratch[..], frame);
            self.cpu.finish(start);
            if size != Ok(expected) {
                return Err("invalid zstd level block");
            }
            Ok(&self.scratch)
        }
        #[cfg(not(all(feature = "native", not(target_arch = "wasm32"))))]
        {
            let _ = (frame, expected);
            Err("unsupported compressed level block")
        }
    }
}
