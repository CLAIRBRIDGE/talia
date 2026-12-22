use super::blocks::{SegmentReader, encode_blocks};
use super::late::late_buffer;
use super::*;
use crate::explore::worker_panic::LockAny;
use std::cmp::{Ordering as Cmp, Reverse};
use std::collections::BinaryHeap;

#[path = "seen_edges_encode.rs"]
mod encode;
#[path = "seen_edges_fp.rs"]
mod fp;
#[path = "seen_edges_merge.rs"]
mod merge;
#[path = "seen_edges_pass.rs"]
mod pass;
#[path = "seen_edges_sweep.rs"]
mod sweep;
use fp::FpRows;
use merge::{pack, split};
use pass::{Env, count_error, join, remove_file, resolve};

pub(in crate::explore) type StateId = u32;

pub(in crate::explore) struct EdgeRow {
    pub(in crate::explore) source: StateId,
    pub(in crate::explore) t: u32,
    pub(in crate::explore) target_fp: u128,
    pub(in crate::explore) target_key: Option<EncodedState>,
    pub(in crate::explore) payload: Box<[u8]>,
}

pub(in crate::explore) struct EdgeResolved {
    pub(in crate::explore) source: StateId,
    pub(in crate::explore) t: u32,
    pub(in crate::explore) target: StateId,
    pub(in crate::explore) payload: Box<[u8]>,
}

pub(in crate::explore) struct IdQuery<'a> {
    pub(in crate::explore) fp: u128,
    pub(in crate::explore) key: Option<&'a [u8]>,
}

pub(in crate::explore) trait IdLookup {
    fn restart(&mut self) {}

    fn lookup(
        &mut self,
        queries: &[IdQuery<'_>],
        out: &mut Vec<Option<StateId>>,
    ) -> Result<(), SeenError>;
}

#[derive(Debug, PartialEq, Eq)]
pub(in crate::explore) enum EdgeEnd {
    Delivered(u64),
    Stopped,
}

#[derive(Default)]
pub(in crate::explore) struct EdgeBuffers {
    rows: Vec<Cand>,
    pushed: u64,
}

impl EdgeBuffers {
    pub(in crate::explore) fn push(&mut self, row: EdgeRow) -> usize {
        self.pushed += 1;
        if fault("edge-drop-row") {
            return 0;
        }
        let cand = pack(row);
        let block = cand.key.as_ref().map_or(0, EncodedState::allocated_bytes);
        let before = self.rows.capacity();
        self.rows.push(cand);
        block + (self.rows.capacity() - before) * std::mem::size_of::<Cand>()
    }

    pub(in crate::explore) fn is_empty(&self) -> bool {
        self.pushed == 0
    }

    pub(in crate::explore) fn pushed(&self) -> u64 {
        self.pushed
    }
}

pub(super) struct EdgeSpool {
    out: Option<Out>,
    path: PathBuf,
    blocks: u64,
    bytes: u64,
    segments: Vec<Vec<Segment>>,
    written: Vec<u64>,
    join_ns: u64,
    join_parts: [u64; 5],
    fp: Option<FpRows>,
}

#[derive(Default)]
pub(super) struct EdgeState {
    handed: Vec<EdgeBuffers>,
    spool: Option<EdgeSpool>,
}

impl SeenDisk {
    pub(in crate::explore) fn note_ram_ids<'k>(
        &self,
        ids: impl Iterator<Item = (Fingerprint, &'k [u8], u32)>,
    ) {
        let mut map = self.ram_ids.lock_any();
        for (fp, key, id) in ids {
            map.entry(fp_word(fp))
                .or_default()
                .push((key.to_vec().into_boxed_slice(), id));
        }
    }

    pub(in crate::explore) fn take_ram_ids(&self) -> Vec<(Fingerprint, u32)> {
        let map = std::mem::take(&mut *self.ram_ids.lock_any());
        let mut list = Vec::with_capacity(map.values().map(|ids| ids.len()).sum());
        list.extend(map.into_iter().flat_map(|(fp, ids)| {
            ids.into_iter()
                .map(move |(_, id)| (Fingerprint((fp >> 64) as u64, fp as u64), id))
        }));
        list.sort_unstable_by_key(|&(_, id)| id);
        list
    }

    pub(in crate::explore) fn hand_edges(&self, buffers: EdgeBuffers) {
        if !buffers.is_empty() {
            self.edges.lock_any().handed.push(buffers);
        }
    }

    pub(super) fn drop_pending_edges(&self) {
        self.edges.lock_any().handed.clear();
    }
}

fn pass_budget() -> usize {
    #[cfg(test)]
    if let Some(bytes) = BUDGET.get() {
        return bytes;
    }
    late_buffer()
}

#[cfg(test)]
thread_local! {
    static BUDGET: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    static FAULT: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
}

fn fault(name: &'static str) -> bool {
    #[cfg(test)]
    if let Some(selected) = FAULT.get() {
        if selected == name {
            FAULT.set(None);
            return true;
        }
        return false;
    }
    fault_now(name)
}

fn edge_trace() -> Option<&'static Mutex<fs::File>> {
    static SINK: std::sync::OnceLock<Option<Mutex<fs::File>>> = std::sync::OnceLock::new();
    SINK.get_or_init(|| {
        let path = crate::test_hook!("EDGE_TRACE")
            .ok()
            .filter(|path| !path.is_empty())?;
        let file = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(&path)
            .unwrap_or_else(|error| {
                panic!("{}={path}: {error}", crate::test_hook!(name "EDGE_TRACE"))
            });
        Some(Mutex::new(file))
    })
    .as_ref()
}

pub(in crate::explore) fn trace_enabled() -> bool {
    edge_trace().is_some()
}

pub(in crate::explore) fn trace_at_once(source: u32, t: u32, target: u32, fp: u128, key: &[u8]) {
    trace_line(serde_json::json!({
        "row": "edge", "source": source, "t": t, "target": target,
        "fp": fp.to_string(), "key": hex(key), "place": "at_once"
    }));
}

fn trace_line(line: serde_json::Value) {
    use std::io::Write;
    if let Some(sink) = edge_trace() {
        let mut file = sink.lock_any();
        writeln!(file, "{line}").expect("the edge trace file is written");
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

struct TracedIds<'a> {
    inner: &'a mut dyn IdLookup,
}

impl IdLookup for TracedIds<'_> {
    fn lookup(
        &mut self,
        queries: &[IdQuery<'_>],
        out: &mut Vec<Option<StateId>>,
    ) -> Result<(), SeenError> {
        let first = out.len();
        self.inner.lookup(queries, out)?;
        for (query, answer) in queries.iter().zip(&out[first..]) {
            trace_line(serde_json::json!({
                "row": "lookup", "fp": query.fp.to_string(), "key": query.key.map(hex),
                "id": answer, "place": "disk"
            }));
        }
        Ok(())
    }
}

impl<'model> Search<'_, 'model> {
    fn with_edge_env<T>(
        &self,
        shared: &mut Shared<'model>,
        run: impl FnOnce(&mut EdgeState, &mut Env<'_, Graph<'model>>) -> T,
    ) -> T {
        let held = shared.graph.states.len();
        let charge = self.seen.phase_b_live_charge();
        let set_live = |bytes: usize| charge.set(bytes);
        let stop = || self.stop_due();
        let mut env = Env {
            ctx: &mut shared.graph,
            spill_of: |graph| graph.spill.as_mut().expect("a spill folder"),
            held,
            direct: direct_io::wanted(self.options),
            by_fp: self.at_once,
            exact: self.seen.is_exact(),
            budget: pass_budget(),
            set_live: &set_live,
            stop: &stop,
        };
        let mut state = std::mem::take(&mut *self.seen_disk.edges.lock_any());
        let out = run(&mut state, &mut env);
        *self.seen_disk.edges.lock_any() = state;
        out
    }

    pub(super) fn join_edges(
        &self,
        shared: &mut Shared<'model>,
        level: usize,
    ) -> Result<(), String> {
        let handed = std::mem::take(&mut self.seen_disk.edges.lock_any().handed);
        if handed.is_empty() {
            return Ok(());
        }
        self.with_edge_env(shared, |state, env| join(state, env, level, handed))
    }

    pub(in crate::explore) fn resolve_edges_with(
        &self,
        shared: &mut Shared<'model>,
        level: usize,
        ids: &mut dyn IdLookup,
        deliver: &mut dyn FnMut(&mut Graph<'model>, EdgeResolved) -> Result<(), String>,
    ) -> Result<EdgeEnd, SeenError> {
        if self.stopped.load(Ordering::Relaxed) {
            self.drop_edges(shared);
            return Ok(EdgeEnd::Stopped);
        }
        self.join_edges(shared, level)?;
        let Some(spool) = self.seen_disk.edges.lock_any().spool.take() else {
            return Ok(EdgeEnd::Delivered(0));
        };
        let mut traced_ids = TracedIds { inner: &mut *ids };
        let mut traced_deliver = |graph: &mut Graph<'model>, row: EdgeResolved| {
            trace_line(serde_json::json!({
                "row": "edge", "source": row.source, "t": row.t, "target": row.target,
                "fp": null, "key": null, "place": "disk"
            }));
            deliver(graph, row)
        };
        let (ids, deliver): (
            &mut dyn IdLookup,
            &mut dyn FnMut(&mut Graph<'model>, EdgeResolved) -> Result<(), String>,
        ) = if edge_trace().is_some() {
            (&mut traced_ids, &mut traced_deliver)
        } else {
            (ids, deliver)
        };
        self.with_edge_env(shared, |_, env| resolve(spool, env, level, ids, deliver))
    }

    pub(in crate::explore) fn resolve_edges_ram(
        &self,
        shared: &mut Shared<'model>,
        deliver: &mut dyn FnMut(&mut Graph<'model>, EdgeResolved) -> Result<(), String>,
    ) -> Result<EdgeEnd, SeenError> {
        if self.stopped.load(Ordering::Relaxed) {
            self.seen_disk.drop_pending_edges();
            return Ok(EdgeEnd::Stopped);
        }
        let handed = std::mem::take(&mut self.seen_disk.edges.lock_any().handed);
        let pushed: u64 = handed.iter().map(EdgeBuffers::pushed).sum();
        if pushed == 0 {
            return Ok(EdgeEnd::Delivered(0));
        }
        let mut rows: Vec<Cand> = Vec::new();
        let mut lost = fault("edge-lose-buffer");
        for mut buffer in handed {
            if std::mem::take(&mut lost) {
                continue;
            }
            rows.append(&mut buffer.rows);
        }
        if rows.len() as u64 != pushed {
            return Err(count_error(
                6,
                "rows taken at the end of a level",
                rows.len() as u64,
                pushed,
            )
            .into());
        }
        rows.sort_unstable_by_key(|row| (row.position, row.t));
        let ids = self.seen_disk.ram_ids.lock_any();
        let mut delivered = 0u64;
        for row in rows {
            let (key, payload) = split(&row);
            let target = ids
                .get(&row.fp)
                .and_then(|list| list.iter().find(|(held, _)| **held == *key))
                .map(|&(_, id)| id);
            let Some(target) = target else {
                return Err(format!(
                    "the edge from state {} (transition {}) reaches a state that has no ID",
                    row.position, row.t
                )
                .into());
            };
            trace_line(serde_json::json!({
                "row": "edge", "source": row.position, "t": row.t, "target": target,
                "fp": row.fp.to_string(), "key": hex(key), "place": "memory"
            }));
            let payload = payload.to_vec().into_boxed_slice();
            deliver(
                &mut shared.graph,
                EdgeResolved {
                    source: row.position,
                    t: row.t,
                    target,
                    payload,
                },
            )?;
            delivered += 1;
        }
        if delivered != pushed {
            return Err(count_error(7, "rows delivered", delivered, pushed).into());
        }
        Ok(EdgeEnd::Delivered(delivered))
    }

    pub(in crate::explore) fn drop_edges(&self, shared: &mut Shared<'model>) {
        self.seen_disk.drop_pending_edges();
        let spool = self.seen_disk.edges.lock_any().spool.take();
        if let Some(EdgeSpool {
            out,
            path,
            bytes,
            fp,
            ..
        }) = spool
        {
            drop(out);
            let spill = shared.graph.spill.as_mut().expect("a spill folder");
            remove_file(spill, &path, bytes);
            if let Some(mut fp) = fp {
                drop(fp.out.take());
                let (rows_path, rows_bytes) = fp.file();
                remove_file(spill, rows_path, rows_bytes);
            }
        }
    }
}

#[cfg(test)]
#[path = "seen_edges_tests.rs"]
mod tests;
