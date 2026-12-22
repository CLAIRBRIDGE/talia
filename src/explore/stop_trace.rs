use super::cut_parts::Cut;
use super::*;
use std::cell::Cell;
use std::sync::atomic::{AtomicU64, AtomicUsize};

#[derive(Clone, Copy)]
pub(in crate::explore) enum ErrorKind {
    Expansion,
    Check,
    CheckAtPublication,
    Initial,
    Other,
}

impl ErrorKind {
    fn name(self) -> &'static str {
        match self {
            ErrorKind::Expansion => "expansion",
            ErrorKind::Check => "invariant check",
            ErrorKind::CheckAtPublication => "invariant check at publication",
            ErrorKind::Initial => "initial check",
            ErrorKind::Other => "other",
        }
    }
}

#[derive(Clone, Copy, Default)]
struct WorkerLevel {
    fetched: u32,
    finished: u32,
    cut: Option<(u32, u32, u32)>,
    checks_cut: u32,
}

thread_local! {
    static WORKER: Cell<Option<usize>> = const { Cell::new(None) };
    static AT: Cell<(u32, u32)> = const { Cell::new((u32::MAX, 0)) };
    static LEVEL_OF_WORKER: Cell<WorkerLevel> = const {
        Cell::new(WorkerLevel { fetched: 0, finished: 0, cut: None, checks_cut: 0 })
    };
}

static NEXT_WORKER: AtomicUsize = AtomicUsize::new(0);
static LEVEL: AtomicUsize = AtomicUsize::new(0);

const ERRORS_EXPANSION: usize = 0;
const ERRORS_CHECK: usize = 1;
const ERRORS_OTHER: usize = 2;
const ERRORS_WITHOUT_PLACE: usize = 3;
const WORKERS_STOPPED: usize = 4;
const SOURCES_CUT: usize = 5;
const SOURCES_FINISHED_AFTER_STOP: usize = 6;
const CHECKS_CUT: usize = 7;
const STATES_DROPPED: usize = 8;
const RECORDS_DROPPED: usize = 9;
static COUNTS: [AtomicU64; 10] = [const { AtomicU64::new(0) }; 10];

pub(super) fn on(search: &Search<'_, '_>) -> bool {
    on_options(search.options)
}

pub(in crate::explore) fn on_options(options: &Options) -> bool {
    crate::observe::engine_log_on() && (options.deterministic || options.tlc_parity)
}

fn worker() -> usize {
    WORKER.with(|worker| {
        *worker.get().get_or_insert_with(|| {
            let id = NEXT_WORKER.fetch_add(1, Ordering::Relaxed);
            worker.set(Some(id));
            id
        })
    })
}

fn add(counter: usize, by: u64) {
    COUNTS[counter].fetch_add(by, Ordering::Relaxed);
}

pub(super) fn level_start(level: usize) {
    LEVEL.store(level, Ordering::Relaxed);
}

pub(super) fn worker_start() {
    LEVEL_OF_WORKER.with(|cell| cell.set(WorkerLevel::default()));
    AT.with(|at| at.set((u32::MAX, 0)));
}

pub(super) fn source(key: u32) {
    AT.with(|at| at.set((key, 0)));
    LEVEL_OF_WORKER.with(|cell| {
        let mut level = cell.get();
        level.fetched += 1;
        cell.set(level);
    });
}

pub(super) fn transition(t: usize) {
    AT.with(|at| at.set((at.get().0, t as u32)));
}

pub(super) fn source_done() {
    let source = AT.with(Cell::get).0;
    LEVEL_OF_WORKER.with(|cell| {
        let mut level = cell.get();
        if level.cut.is_none_or(|(cut, _, _)| cut != source) {
            level.finished += 1;
        }
        cell.set(level);
    });
}

pub(super) fn cut_short(t: usize, of: usize) {
    let source = AT.with(Cell::get).0;
    LEVEL_OF_WORKER.with(|cell| {
        let mut level = cell.get();
        level.cut = Some((source, t as u32, of as u32));
        cell.set(level);
    });
    add(SOURCES_CUT, 1);
}

pub(super) fn check_cut() {
    LEVEL_OF_WORKER.with(|cell| {
        let mut level = cell.get();
        level.checks_cut += 1;
        cell.set(level);
    });
    add(CHECKS_CUT, 1);
}

fn place(place: Option<(u32, u32)>) -> serde_json::Value {
    match place {
        Some((source, t)) => serde_json::json!({"source": source, "t": t}),
        None => serde_json::Value::from("no place"),
    }
}

pub(in crate::explore) fn error(
    kind: ErrorKind,
    at: Option<(u32, u32)>,
    kept: bool,
    set_stop: bool,
    text: &str,
) {
    add(
        match kind {
            ErrorKind::Expansion => ERRORS_EXPANSION,
            ErrorKind::Check | ErrorKind::CheckAtPublication | ErrorKind::Initial => ERRORS_CHECK,
            ErrorKind::Other => ERRORS_OTHER,
        },
        1,
    );
    if at.is_none() {
        add(ERRORS_WITHOUT_PLACE, 1);
    }
    let (worker, on) = (worker(), AT.with(Cell::get));
    let level = LEVEL.load(Ordering::Relaxed);
    let on = (on.0 != u32::MAX).then_some(on);
    crate::observe::engine_event("run_error", || {
        serde_json::json!({
            "level": level, "worker": worker, "kind": kind.name(), "place": place(at),
            "worker_on": place(on), "kept": kept, "error": text,
        })
    });
    if set_stop {
        crate::observe::engine_event("stop_flag", || {
            serde_json::json!({
                "level": level, "worker": worker, "by": "run_error", "kind": kind.name(),
                "place": place(at),
            })
        });
    }
}

pub(in crate::explore) fn error_at_state(
    options: &Options,
    kind: ErrorKind,
    state: usize,
    text: impl Fn() -> String,
) {
    if !on_options(options) {
        return;
    }
    add(
        match kind {
            ErrorKind::Expansion => ERRORS_EXPANSION,
            ErrorKind::Other => ERRORS_OTHER,
            _ => ERRORS_CHECK,
        },
        1,
    );
    crate::observe::engine_event("run_error", || {
        serde_json::json!({
            "kind": kind.name(), "place": {"state": state}, "kept": true, "error": text(),
        })
    });
}

pub(super) fn error_at_winner(state: usize, claimed: (u32, u32), winner: (u32, u32)) {
    crate::observe::engine_event("error_place_winner", || {
        serde_json::json!({
            "level": LEVEL.load(Ordering::Relaxed), "state": state,
            "claimed": place(Some(claimed)), "winner": place(Some(winner)),
        })
    });
}

pub(super) fn stop_at_place(source: usize, t: i64) {
    crate::observe::engine_event("stop_flag", || {
        serde_json::json!({
            "level": LEVEL.load(Ordering::Relaxed), "by": "error place",
            "place": {"source": source, "t": t},
        })
    });
}

pub(super) fn worker_end(stopped: bool, exit: &'static str, cursor: usize) {
    let level = LEVEL_OF_WORKER.with(Cell::get);
    if !stopped && level.cut.is_none() && level.checks_cut == 0 {
        return;
    }
    add(WORKERS_STOPPED, 1);
    add(SOURCES_FINISHED_AFTER_STOP, u64::from(level.finished));
    let worker = worker();
    let at = AT.with(Cell::get);
    crate::observe::engine_event("worker_stop", || {
        serde_json::json!({
            "level": LEVEL.load(Ordering::Relaxed),
            "worker": worker,
            "fetched": level.fetched,
            "finished": level.finished,
            "cut": level.cut.map(|(source, t, of)| serde_json::json!({"source": source, "t": t, "of": of})),
            "last_source": (at.0 != u32::MAX).then_some(at.0),
            "checks_cut": level.checks_cut,
            "exit": exit,
            "cursor": cursor,
        })
    });
}

pub(super) struct Traced {
    error_place: Option<(u32, u32)>,
    records: usize,
}

pub(super) fn cut_by(by_limit: bool, by_ids: bool, error: Option<Cut>, cut: Cut) -> &'static str {
    if by_limit {
        "limit"
    } else if by_ids {
        "ids"
    } else if error.is_some_and(|error| (error.source, error.t) == (cut.source, cut.t)) {
        "error"
    } else {
        "stop record"
    }
}

impl<'model> Search<'_, 'model> {
    pub(super) fn trace_level_start(&self, error_place: Option<(u32, u32)>) -> Option<Traced> {
        on(self).then(|| Traced {
            error_place,
            records: self.record_count(),
        })
    }

    pub(super) fn trace_level_end(
        &self,
        traced: Option<Traced>,
        shared: &Shared<'model>,
        states: usize,
        kept: usize,
        cut: Option<(Cut, &'static str)>,
    ) {
        let Some(traced) = traced else {
            return;
        };
        if cut.is_none() && !self.stopped.load(Ordering::Relaxed) {
            return;
        }
        let records_after = self.record_count();
        add(STATES_DROPPED, (states - kept) as u64);
        add(RECORDS_DROPPED, (traced.records - records_after) as u64);
        let transitions = shared.graph.transitions;
        crate::observe::engine_event("stop_level", || {
            serde_json::json!({
                "level": LEVEL.load(Ordering::Relaxed),
                "states": states,
                "kept": kept,
                "dropped": states - kept,
                "records_kept": records_after,
                "records_dropped": traced.records - records_after,
                "transitions": transitions,
                "cut": cut.map(|(cut, by)| {
                    serde_json::json!({"source": cut.source, "t": cut.t, "through": cut.through, "by": by})
                }),
                "error_place": traced.error_place.map_or(serde_json::Value::Null, |at| place(Some(at))),
            })
        });
    }
}

pub(super) fn counters_event() {
    let read = |counter: usize| COUNTS[counter].load(Ordering::Relaxed);
    crate::observe::engine_event("stop_counts", || {
        serde_json::json!({
            "errors_expansion": read(ERRORS_EXPANSION),
            "errors_check": read(ERRORS_CHECK),
            "errors_other": read(ERRORS_OTHER),
            "errors_without_place": read(ERRORS_WITHOUT_PLACE),
            "workers_stopped": read(WORKERS_STOPPED),
            "sources_cut": read(SOURCES_CUT),
            "sources_finished_by_stopped_workers": read(SOURCES_FINISHED_AFTER_STOP),
            "checks_cut": read(CHECKS_CUT),
            "states_dropped": read(STATES_DROPPED),
            "records_dropped": read(RECORDS_DROPPED),
        })
    });
}
