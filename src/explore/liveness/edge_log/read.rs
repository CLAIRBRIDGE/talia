use super::*;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

static LOADS: AtomicU64 = AtomicU64::new(0);
static BYTES: AtomicU64 = AtomicU64::new(0);
static READ_NS: AtomicU64 = AtomicU64::new(0);
static PARSE_NS: AtomicU64 = AtomicU64::new(0);
static LOOKUPS: AtomicU64 = AtomicU64::new(0);
static PEAK_CACHE_BYTES: AtomicU64 = AtomicU64::new(0);

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
pub(in crate::explore::liveness) fn cache_counters() -> (u64, u64) {
    (LOOKUPS.load(Relaxed), PEAK_CACHE_BYTES.load(Relaxed))
}

pub(in crate::explore::liveness) fn cache_budget(options: &Options) -> usize {
    const MIB: usize = 1 << 20;
    if options.disabled_optimizations.edge_log_cache {
        return 0;
    }
    if let Some(bytes) = super::settings::cache_bytes() {
        return bytes;
    }
    options
        .memory_limit_mb
        .map_or(64 * MIB, |mb| (mb.saturating_mul(MIB) / 16).min(64 * MIB))
}

const MAX_OPEN_FILES: usize = 32;

pub(super) fn open_file_limit(soft: Option<u64>) -> usize {
    soft.map_or(MAX_OPEN_FILES, |soft| {
        usize::try_from(soft.saturating_sub(RESERVED_FDS))
            .unwrap_or(MAX_OPEN_FILES)
            .clamp(1, MAX_OPEN_FILES)
    })
}

struct OpenFiles {
    limit: usize,
    clock: u64,
    entries: Vec<(usize, u64, File)>,
    #[cfg(test)]
    opens: usize,
    #[cfg(test)]
    peak: usize,
}

impl OpenFiles {
    fn new(limit: usize) -> Self {
        Self {
            limit: limit.max(1),
            clock: 0,
            entries: Vec::new(),
            #[cfg(test)]
            opens: 0,
            #[cfg(test)]
            peak: 0,
        }
    }

    fn memory_bytes(&self) -> usize {
        self.entries.capacity() * std::mem::size_of::<(usize, u64, File)>()
    }

    fn open(&mut self, segment: usize, path: &std::path::Path) -> Result<&File, String> {
        if let Some(pos) = self.entries.iter().position(|(id, _, _)| *id == segment) {
            self.clock += 1;
            self.entries[pos].1 = self.clock;
            return Ok(&self.entries[pos].2);
        }
        if self.entries.len() >= self.limit
            && let Some((evict, _)) = self
                .entries
                .iter()
                .enumerate()
                .min_by_key(|(_, (_, used, _))| *used)
        {
            self.entries.swap_remove(evict);
        }
        let file = File::open(path)
            .map_err(|error| format!("cannot open edge log {}: {error}", path.display()))?;
        self.clock += 1;
        self.entries.push((segment, self.clock, file));
        #[cfg(test)]
        {
            self.opens += 1;
            self.peak = self.peak.max(self.entries.len());
        }
        Ok(&self.entries.last().expect("inserted open file").2)
    }
}

pub(in crate::explore::liveness) struct BlockCache {
    budget: usize,
    bytes: usize,
    clock: u64,
    slots: Vec<Option<Slot>>,
    free: Vec<usize>,
    index: HashMap<u64, usize>,
    files: OpenFiles,
}

struct Slot {
    key: u64,
    used: u64,
    block: Block,
}

impl BlockCache {
    pub(in crate::explore::liveness) fn new(budget: usize) -> Self {
        Self::with_open_limit(budget, open_file_limit(crate::memory::files::soft_limit()))
    }

    pub(super) fn with_open_limit(budget: usize, max_open: usize) -> Self {
        Self {
            budget,
            bytes: 0,
            clock: 0,
            slots: Vec::new(),
            free: Vec::new(),
            index: HashMap::default(),
            files: OpenFiles::new(max_open),
        }
    }

    pub(in crate::explore::liveness) fn memory_bytes(&self) -> usize {
        self.bytes
            + self.slots.capacity() * std::mem::size_of::<Option<Slot>>()
            + self.free.capacity() * std::mem::size_of::<usize>()
            + self.index.capacity() * (2 * std::mem::size_of::<usize>() + 8)
            + self.files.memory_bytes()
    }

    #[cfg(test)]
    pub(super) fn held(&self) -> (usize, usize) {
        (self.bytes, self.index.len())
    }

    #[cfg(test)]
    pub(super) fn open_stats(&self) -> (usize, usize, usize) {
        (self.files.entries.len(), self.files.peak, self.files.opens)
    }

    fn lookup(&mut self, key: u64) -> Option<usize> {
        let slot = *self.index.get(&key)?;
        self.clock += 1;
        self.slots[slot].as_mut().expect("a slot of the index").used = self.clock;
        Some(slot)
    }

    fn insert(&mut self, key: u64, block: Block) -> usize {
        self.clock += 1;
        self.bytes += block.memory_bytes();
        PEAK_CACHE_BYTES.fetch_max(self.bytes as u64, Relaxed);
        let slot = match self.free.pop() {
            Some(slot) => slot,
            None => {
                self.slots.push(None);
                self.slots.len() - 1
            }
        };
        self.slots[slot] = Some(Slot {
            key,
            used: self.clock,
            block,
        });
        self.index.insert(key, slot);
        if self.bytes > self.budget {
            let target = self.budget - self.budget / 8;
            let mut old: Vec<(u64, usize)> = self
                .slots
                .iter()
                .enumerate()
                .filter_map(|(at, slot)| slot.as_ref().map(|slot| (slot.used, at)))
                .filter(|(_, at)| *at != slot)
                .collect();
            old.sort_unstable();
            for (_, at) in old {
                if self.bytes <= target {
                    break;
                }
                let gone = self.slots[at].take().expect("a live slot");
                self.bytes -= gone.block.memory_bytes();
                self.index.remove(&gone.key);
                self.free.push(at);
            }
        }
        slot
    }
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
pub(in crate::explore::liveness) fn block_counters() -> (u64, u64, u64, u64) {
    (
        LOADS.load(Relaxed),
        BYTES.load(Relaxed),
        READ_NS.load(Relaxed),
        PARSE_NS.load(Relaxed),
    )
}

impl EdgeLog {
    fn stopped(&self, state: u32) -> Result<usize, usize> {
        let stopped = &self.stutters.as_ref().expect("a ready log").stopped;
        stopped.binary_search(&state)
    }

    pub(in crate::explore::liveness) fn successors(
        &self,
        source: u32,
        cache: &mut BlockCache,
        out: &mut Vec<(u32, u32, u64)>,
    ) -> Result<(), String> {
        out.clear();
        let rank = match self.stopped(source) {
            Ok(_) => return Ok(()),
            Err(rank) => rank,
        };
        let block = self.block(source as usize, cache)?;
        let at = source as usize - block.first;
        let (start, end) = (block.starts[at] as usize, block.starts[at + 1] as usize);
        out.extend(
            block.records[start..end]
                .iter()
                .filter(|(_, target, _)| self.stopped(*target).is_err()),
        );
        let first = self.stutters.as_ref().expect("a ready log").first_edge;
        let stutter = first + source as usize - rank;
        out.push((
            u32::try_from(stutter).map_err(|_| "an edge ID past the 32-bit range".to_string())?,
            source,
            0,
        ));
        Ok(())
    }

    pub(in crate::explore::liveness) fn any_flag(
        &self,
        source: u32,
        bit: usize,
        cache: &mut BlockCache,
    ) -> Result<bool, String> {
        let block = self.block(source as usize, cache)?;
        let at = source as usize - block.first;
        let (start, end) = (block.starts[at] as usize, block.starts[at + 1] as usize);
        Ok(block.records[start..end]
            .iter()
            .any(|(_, _, flags)| flags & (1 << bit) != 0))
    }

    fn block<'c>(&self, source: usize, cache: &'c mut BlockCache) -> Result<&'c Block, String> {
        let level = self.levels.partition_point(|level| level.end <= source);
        let Some(level_info) = self.levels.get(level).filter(|level| level.first <= source) else {
            return Err(format!("no level holds the edges of state {source}"));
        };
        let index = level_info
            .fences
            .partition_point(|(first, _)| *first as usize <= source)
            .saturating_sub(1);
        LOOKUPS.fetch_add(1, Relaxed);
        let key = (level as u64) << 32 | index as u64;
        if let Some(slot) = cache.lookup(key) {
            return Ok(&cache.slots[slot]
                .as_ref()
                .expect("a slot of the index")
                .block);
        }
        let (first, offset) = level_info.fences[index];
        let end = level_info
            .fences
            .get(index + 1)
            .map_or(level_info.end_offset, |(_, offset)| *offset);
        let mut bytes = vec![0; (end - offset) as usize];
        let segment = &self.segments[level_info.segment];
        let timed = crate::observe::engine_log_on().then(crate::clock::Instant::now);
        LOADS.fetch_add(1, Relaxed);
        BYTES.fetch_add(bytes.len() as u64, Relaxed);
        let file = cache.files.open(level_info.segment, &segment.path)?;
        read_at(file, &mut bytes, offset).map_err(|error| {
            format!(
                "cannot read the edge log {} at {offset}: {error}",
                segment.path.display()
            )
        })?;
        let parsed = timed.map(|started| {
            READ_NS.fetch_add(started.elapsed().as_nanos() as u64, Relaxed);
            crate::clock::Instant::now()
        });
        let block = parse_block(&bytes, first as usize);
        if let Some(started) = parsed {
            PARSE_NS.fetch_add(started.elapsed().as_nanos() as u64, Relaxed);
        }
        let block = block.map_err(|error| {
            format!(
                "edge log {} block of state {first}: {error}",
                segment.path.display()
            )
        })?;
        if source >= block.first + block.starts.len() - 1 {
            return Err(format!("no block holds the edges of state {source}"));
        }
        let slot = cache.insert(key, block);
        Ok(&cache.slots[slot]
            .as_ref()
            .expect("a slot of the index")
            .block)
    }
}
