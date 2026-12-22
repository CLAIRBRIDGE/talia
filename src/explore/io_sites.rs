use std::io::Write;
use std::sync::atomic::{AtomicU64, Ordering};

#[derive(Clone, Copy)]
#[cfg_attr(target_arch = "wasm32", allow(dead_code))]
pub(in crate::explore) enum Site {
    Columns,
    EdgeLog,
    SeenBlocks,
    StorageChunk,
    StorageState,
    StorageRun,
    LevelBlock,
    LevelStream,
}

const NAMES: [&str; 8] = [
    "columns",
    "edge_log",
    "seen_blocks",
    "storage_chunk",
    "storage_state",
    "storage_run",
    "level_block",
    "level_stream",
];
static CALLS: [AtomicU64; 8] = [const { AtomicU64::new(0) }; 8];
static BYTES: [AtomicU64; 8] = [const { AtomicU64::new(0) }; 8];

pub(in crate::explore) fn count(site: Site, bytes: usize) {
    CALLS[site as usize].fetch_add(1, Ordering::Relaxed);
    BYTES[site as usize].fetch_add(bytes as u64, Ordering::Relaxed);
    #[cfg(feature = "counters")]
    stacks::note(site);
}

#[cfg(feature = "counters")]
mod stacks {
    use super::Site;
    use std::collections::HashMap;
    use std::sync::{Mutex, OnceLock};

    static TABLE: Mutex<Option<HashMap<String, u64>>> = Mutex::new(None);

    fn on() -> bool {
        static ON: OnceLock<bool> = OnceLock::new();
        *ON.get_or_init(|| std::env::var("TALIA_IO_STACKS").is_ok_and(|value| value == "1"))
    }

    pub(super) fn note(site: Site) {
        if !on() || !matches!(site, Site::Columns | Site::StorageState) {
            return;
        }
        let trace = std::backtrace::Backtrace::force_capture().to_string();
        let frames: Vec<&str> = trace
            .lines()
            .filter(|line| {
                line.trim_start()
                    .chars()
                    .next()
                    .is_some_and(|c| c.is_ascii_digit())
            })
            .filter_map(|line| line.split_once(": ").map(|(_, name)| name.trim()))
            .filter(|name| {
                name.contains("talia")
                    && !name.contains("io_sites")
                    && !name.contains("columns_io::read_at")
            })
            .take(18)
            .collect();
        let name = match site {
            Site::Columns => "columns",
            _ => "storage_state",
        };
        let key = format!("{name} <- {}", frames.join(" <- "));
        *TABLE
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .get_or_insert_with(HashMap::new)
            .entry(key)
            .or_insert(0) += 1;
    }

    pub(super) fn log() {
        let table = TABLE
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(table) = table.as_ref() {
            crate::observe::engine_event("io_stacks", || serde_json::json!({ "stacks": table }));
        }
    }
}

pub(in crate::explore) fn log_summary() {
    #[cfg(feature = "counters")]
    stacks::log();
    crate::observe::engine_event("io_sites", || {
        let mut total = (0u64, 0u64);
        let mut sites = serde_json::Map::new();
        for (index, name) in NAMES.iter().enumerate() {
            let (calls, bytes) = (
                CALLS[index].load(Ordering::Relaxed),
                BYTES[index].load(Ordering::Relaxed),
            );
            total = (total.0 + calls, total.1 + bytes);
            sites.insert(
                (*name).into(),
                serde_json::json!({"calls": calls, "bytes": bytes}),
            );
        }
        serde_json::json!({"sites": sites, "calls": total.0, "bytes": total.1})
    });
}

#[derive(Clone, Copy)]
#[cfg_attr(target_arch = "wasm32", allow(dead_code))]
pub(in crate::explore) enum WSite {
    Columns,
    SeenBlocks,
    Direct,
    LevelBlock,
    EdgeLog,
    EdgeRun,
    Extras,
    TableSpill,
    StorageState,
    EdgeIds,
    SeenMove,
    Stack,
    Bitmap,
}

const WNAMES: [&str; 13] = [
    "columns",
    "seen_blocks",
    "direct",
    "level_block",
    "edge_log",
    "edge_run",
    "extras",
    "table_spill",
    "storage_state",
    "edge_ids",
    "seen_move",
    "stack",
    "bitmap",
];
static WCALLS: [AtomicU64; 13] = [const { AtomicU64::new(0) }; 13];
static WBYTES: [AtomicU64; 13] = [const { AtomicU64::new(0) }; 13];
static WFILES: [AtomicU64; 13] = [const { AtomicU64::new(0) }; 13];
static WFILE_NS: [AtomicU64; 13] = [const { AtomicU64::new(0) }; 13];
const FILE_SITES: [usize; 2] = [WSite::EdgeLog as usize, WSite::EdgeRun as usize];

pub(in crate::explore) fn count_write(site: WSite, bytes: usize) {
    WCALLS[site as usize].fetch_add(1, Ordering::Relaxed);
    WBYTES[site as usize].fetch_add(bytes as u64, Ordering::Relaxed);
}

pub(in crate::explore) fn count_file(site: WSite, took: std::time::Duration) {
    WFILES[site as usize].fetch_add(1, Ordering::Relaxed);
    WFILE_NS[site as usize].fetch_add(took.as_nanos() as u64, Ordering::Relaxed);
}

pub(in crate::explore) struct Counted<W> {
    pub(in crate::explore) inner: W,
    pub(in crate::explore) site: WSite,
}

impl<W: Write> Write for Counted<W> {
    fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
        let written = self.inner.write(bytes)?;
        count_write(self.site, written);
        Ok(written)
    }

    fn flush(&mut self) -> std::io::Result<()> {
        self.inner.flush()
    }
}

pub(in crate::explore) fn log_writes() {
    crate::observe::engine_event("io_writes", || {
        let mut total = (0u64, 0u64);
        let mut sites = serde_json::Map::new();
        for (index, name) in WNAMES.iter().enumerate() {
            let (calls, bytes) = (
                WCALLS[index].load(Ordering::Relaxed),
                WBYTES[index].load(Ordering::Relaxed),
            );
            total = (total.0 + calls, total.1 + bytes);
            let mut site = serde_json::json!({"calls": calls, "bytes": bytes});
            if FILE_SITES.contains(&index) {
                site["files"] = WFILES[index].load(Ordering::Relaxed).into();
                site["file_ms"] = crate::observe::ms(std::time::Duration::from_nanos(
                    WFILE_NS[index].load(Ordering::Relaxed),
                ))
                .into();
            }
            sites.insert((*name).into(), site);
        }
        serde_json::json!({"sites": sites, "calls": total.0, "bytes": total.1})
    });
}
