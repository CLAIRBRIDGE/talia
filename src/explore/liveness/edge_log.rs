use super::*;
mod format;
mod read;
mod runs;
#[cfg(test)]
mod tests;
pub(in crate::explore::liveness) use format::read_at;
use format::{BlockWriter, parse_block, u32_at};
pub(in crate::explore::liveness) use read::BlockCache;
pub(super) use read::cache_budget;
#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
pub(in crate::explore::liveness) use read::{block_counters, cache_counters};
use runs::{Input, RunWriter, merge};

const MAGIC: &[u8; 4] = b"TLE1";
const HEADER_BYTES: usize = 20;
const CHECKSUM_BYTES: usize = 16;
const RECORD_BYTES: usize = 16;
const FAN_IN: usize = 64;
const BLOCK_BYTES: usize = 16 << 10;
const BUFFER_BYTES: usize = 64 << 20;
const SEGMENT_BYTES: u64 = 256 << 20;
const RESERVED_FDS: u64 = 48;
const POLL_RECORDS: usize = 1 << 16;
const CUT: &str = "the level end stopped";

mod settings {
    use std::sync::OnceLock;

    fn read(name: &str) -> Option<usize> {
        crate::test_hook::var(name).ok()?.parse().ok()
    }

    pub(super) fn buffer_records() -> Option<usize> {
        static VALUE: OnceLock<Option<usize>> = OnceLock::new();
        *VALUE.get_or_init(|| read(crate::test_hook!(name "EDGE_LOG_BUFFER_RECORDS")))
    }

    pub(super) fn cache_bytes() -> Option<usize> {
        static VALUE: OnceLock<Option<usize>> = OnceLock::new();
        *VALUE.get_or_init(|| read(crate::test_hook!(name "EDGE_LOG_CACHE_BYTES")))
    }

    pub(super) fn poll_records() -> Option<usize> {
        static VALUE: OnceLock<Option<usize>> = OnceLock::new();
        *VALUE.get_or_init(|| read(crate::test_hook!(name "EDGE_LOG_POLL_RECORDS")))
    }
}

struct Poll<'s> {
    stop: &'s dyn Fn() -> bool,
    every: usize,
    count: usize,
    cut: bool,
}

impl Poll<'_> {
    fn now(&mut self) -> Result<(), String> {
        if (self.stop)() {
            self.cut = true;
            return Err(CUT.into());
        }
        Ok(())
    }

    fn tick(&mut self) -> Result<(), String> {
        self.count += 1;
        if self.count < self.every {
            return Ok(());
        }
        self.count = 0;
        self.now()
    }
}

type Pending = [u32; 5];

struct Segment {
    path: PathBuf,
    bytes: u64,
}

struct ActiveSegment {
    index: usize,
    file: File,
}

struct Level {
    segment: usize,
    first: usize,
    end: usize,
    fences: Vec<(u64, u64)>,
    end_offset: u64,
}

struct Stutters {
    first_edge: usize,
    stopped: Vec<u32>,
}

pub(super) struct EdgeLog {
    buffer_records: usize,
    pending: Vec<Pending>,
    runs: Vec<PathBuf>,
    made_runs: usize,
    fan_in: usize,
    segment_bytes: u64,
    poll_records: usize,
    segments: Vec<Segment>,
    active: Option<ActiveSegment>,
    levels: Vec<Level>,
    next_source: usize,
    edges: usize,
    stutters: Option<Stutters>,
    error: Option<String>,
    spill: NativeSpill,
    level_create: std::time::Duration,
}

pub(super) struct Block {
    first: usize,
    starts: Vec<u32>,
    records: Vec<(u32, u32, u64)>,
}

impl Block {
    pub(super) fn memory_bytes(&self) -> usize {
        self.starts.capacity() * 4 + self.records.capacity() * 16
    }
}

impl EdgeLog {
    pub(super) fn new(options: &Options) -> Result<Self, String> {
        let buffer = settings::buffer_records().map_or(BUFFER_BYTES, |records| {
            records * std::mem::size_of::<Pending>()
        });
        let mut log = Self::with_buffer(options, buffer)?;
        if let Some(records) = settings::poll_records() {
            log.poll_records = records.max(1);
        }
        Ok(log)
    }

    fn with_buffer(options: &Options, buffer_bytes: usize) -> Result<Self, String> {
        Ok(Self {
            buffer_records: (buffer_bytes / std::mem::size_of::<Pending>()).max(1),
            pending: Vec::new(),
            runs: Vec::new(),
            made_runs: 0,
            fan_in: FAN_IN,
            segment_bytes: SEGMENT_BYTES,
            poll_records: POLL_RECORDS,
            segments: Vec::new(),
            active: None,
            levels: Vec::new(),
            next_source: 0,
            edges: 0,
            stutters: None,
            error: None,
            spill: NativeSpill::new(options)?,
            level_create: std::time::Duration::ZERO,
        })
    }

    pub(super) fn folder(&self) -> &std::path::Path {
        &self.spill.path
    }

    pub(super) fn memory_bytes(&self) -> usize {
        self.pending.capacity() * std::mem::size_of::<Pending>()
            + self
                .levels
                .iter()
                .map(|level| {
                    std::mem::size_of::<Level>()
                        + level.fences.capacity() * std::mem::size_of::<(u64, u64)>()
                })
                .sum::<usize>()
            + self.segments.capacity() * std::mem::size_of::<Segment>()
            + self
                .stutters
                .as_ref()
                .map_or(0, |stutters| stutters.stopped.capacity() * 4)
    }

    pub(super) fn reserve(&mut self, bytes: u64, states: usize) -> Result<(), String> {
        self.spill.reserve(bytes, states)
    }

    fn fail(&mut self, error: String) {
        if self.error.is_none() {
            self.error = Some(error);
        }
    }

    pub(super) fn push(&mut self, source: usize, edge: usize, target: usize, flags: u64) {
        if self.error.is_some() {
            return;
        }
        if source < self.next_source {
            self.fail(format!(
                "edge {edge} from state {source} after the end of its level"
            ));
            return;
        }
        let (Ok(source), Ok(edge), Ok(target)) = (
            u32::try_from(source),
            u32::try_from(edge),
            u32::try_from(target),
        ) else {
            self.fail("an ID past the 32-bit range".into());
            return;
        };
        self.pending
            .push([source, edge, target, flags as u32, (flags >> 32) as u32]);
        self.edges += 1;
        if self.pending.len() >= self.buffer_records
            && let Err(error) = self.write_run()
        {
            self.fail(error);
        }
    }

    fn run_path(&mut self) -> PathBuf {
        self.made_runs += 1;
        self.spill
            .path
            .join(format!("edges-run-{:06}.bin", self.made_runs))
    }

    fn write_run(&mut self) -> Result<(), String> {
        self.pending.sort_by_key(|record| record[0]);
        let path = self.run_path();
        let bytes = (self.pending.len() * std::mem::size_of::<Pending>()) as u64;
        self.spill.reserve(bytes, self.next_source)?;
        let mut writer = RunWriter::create(&path)?;
        for record in &self.pending {
            writer.write(record)?;
        }
        writer.finish()?;
        self.pending.clear();
        self.runs.push(path);
        Ok(())
    }

    pub(super) fn end_level(&mut self, end: usize, stop: &dyn Fn() -> bool) -> bool {
        if self.error.is_some() || end <= self.next_source {
            return false;
        }
        let started = crate::clock::Instant::now();
        self.level_create = std::time::Duration::ZERO;
        let (level, first, runs) = (self.levels.len(), self.next_source, self.runs.len());
        let mut poll = Poll {
            stop,
            every: self.poll_records,
            count: 0,
            cut: false,
        };
        let result = self.write_level(end, &mut poll);
        let cut = poll.cut;
        crate::observe::engine_event("edge_level", || {
            serde_json::json!({
                "level": level,
                "first": first,
                "end": end,
                "runs": runs,
                "cut": cut,
                "ms": crate::observe::ms(started.elapsed()),
                "create_ms": crate::observe::ms(self.level_create),
            })
        });
        match result {
            Ok(()) => false,
            Err(_) if cut => {
                self.active = None;
                self.fail(CUT.into());
                true
            }
            Err(error) => {
                self.active = None;
                self.fail(error);
                false
            }
        }
    }

    fn effective_fan_in(&self) -> usize {
        fan_in_for_limit(self.fan_in, crate::memory::files::soft_limit())
    }

    fn open_segment(&mut self) -> Result<(usize, u64), String> {
        if let Some(active) = &self.active {
            let bytes = self.segments[active.index].bytes;
            if bytes < self.segment_bytes {
                return Ok((active.index, bytes));
            }
        }
        self.active = None;
        let index = self.segments.len();
        let path = self.spill.path.join(format!("edges-{index:06}.log"));
        let creating = crate::clock::Instant::now();
        let file = OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(&path)
            .map_err(|error| format!("cannot create edge log {}: {error}", path.display()))?;
        self.level_create = creating.elapsed();
        crate::explore::io_sites::count_file(
            crate::explore::io_sites::WSite::EdgeLog,
            self.level_create,
        );
        self.segments.push(Segment { path, bytes: 0 });
        self.active = Some(ActiveSegment { index, file });
        Ok((index, 0))
    }

    fn reduce_runs(&mut self, fan_in: usize, poll: &mut Poll<'_>) -> Result<(), String> {
        while self.runs.len() > fan_in {
            let old = std::mem::take(&mut self.runs);
            for chunk in old.chunks(fan_in) {
                if chunk.len() == 1 {
                    self.runs.push(chunk[0].clone());
                    continue;
                }
                let mut inputs = chunk
                    .iter()
                    .map(Input::open)
                    .collect::<Result<Vec<_>, _>>()?;
                let path = self.run_path();
                let mut writer = RunWriter::create(&path)?;
                let mut records = 0u64;
                merge(&mut inputs, |record| {
                    poll.tick()?;
                    records += 1;
                    writer.write(&record)
                })?;
                writer.finish()?;
                self.spill.reserve(
                    records * std::mem::size_of::<Pending>() as u64,
                    self.next_source,
                )?;
                drop(inputs);
                for path in chunk {
                    let _ = fs::remove_file(path);
                }
                self.runs.push(path);
            }
        }
        Ok(())
    }

    fn write_level(&mut self, end: usize, poll: &mut Poll<'_>) -> Result<(), String> {
        poll.now()?;
        self.reduce_runs(self.effective_fan_in(), poll)?;
        self.pending.sort_by_key(|record| record[0]);
        let mut inputs = self
            .runs
            .iter()
            .map(Input::open)
            .collect::<Result<Vec<_>, _>>()?;
        inputs.push(Input::Memory(std::mem::take(&mut self.pending).into_iter()));
        let first = self.next_source;
        let (segment, base) = self.open_segment()?;
        let path = self.segments[segment].path.clone();
        let active_file = &mut self.active.as_mut().expect("active segment").file;
        let mut writer = BlockWriter {
            file: std::io::BufWriter::new(crate::explore::io_sites::Counted {
                inner: active_file,
                site: crate::explore::io_sites::WSite::EdgeLog,
            }),
            path: &path,
            block: Vec::new(),
            first_source: first,
            sources: 0,
            fences: Vec::new(),
            bytes: base,
            written: 0,
        };
        let mut source = first;
        let mut group: Vec<(u32, u32, u64)> = Vec::new();
        merge(&mut inputs, |record| {
            let from = record[0] as usize;
            if from < source || from >= end {
                return Err(format!(
                    "edge {} from state {from} outside the level of states {first}..{end}",
                    record[1]
                ));
            }
            poll.tick()?;
            while source < from {
                poll.tick()?;
                writer.group(source, &group)?;
                group.clear();
                source += 1;
            }
            group.push((
                record[1],
                record[2],
                u64::from(record[3]) | (u64::from(record[4]) << 32),
            ));
            Ok(())
        })?;
        while source < end {
            poll.tick()?;
            writer.group(source, &group)?;
            group.clear();
            source += 1;
        }
        writer.finish()?;
        let (fences, end_offset, written) = (
            std::mem::take(&mut writer.fences),
            writer.bytes,
            writer.written,
        );
        drop(writer);
        self.spill.reserve(written, end)?;
        self.segments[segment].bytes = end_offset;
        drop(inputs);
        for path in self.runs.drain(..) {
            let _ = fs::remove_file(path);
        }
        self.levels.push(Level {
            segment,
            first,
            end,
            fences,
            end_offset,
        });
        self.next_source = end;
        Ok(())
    }

    pub(super) fn finish(
        &mut self,
        states: usize,
        first_stutter: usize,
        stopped: &HashSet<usize>,
        stop: &dyn Fn() -> bool,
    ) -> bool {
        if self.end_level(states, stop) {
            return true;
        }
        self.active = None;
        let mut stopped: Vec<u32> = stopped.iter().map(|state| *state as u32).collect();
        stopped.sort_unstable();
        self.stutters = Some(Stutters {
            first_edge: first_stutter,
            stopped,
        });
        false
    }

    pub(super) fn ready(&self, states: usize, edges: usize) -> Result<(), String> {
        if let Some(error) = &self.error {
            return Err(error.clone());
        }
        let Some(stutters) = &self.stutters else {
            return Err("the search did not end".into());
        };
        if self.next_source != states {
            return Err(format!(
                "groups for {} states, {states} in the graph",
                self.next_source
            ));
        }
        let logged = self.edges + states - stutters.stopped.len();
        if stutters.first_edge != self.edges || logged != edges {
            return Err(format!("{logged} edges in the log, {edges} in the graph"));
        }
        Ok(())
    }
}

fn fan_in_for_limit(wanted: usize, soft: Option<u64>) -> usize {
    soft.map_or(wanted, |soft| {
        usize::try_from(soft.saturating_sub(RESERVED_FDS))
            .unwrap_or(wanted)
            .max(2)
            .min(wanted)
    })
}
