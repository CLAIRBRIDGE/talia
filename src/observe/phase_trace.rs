#[cfg(feature = "phase-trace")]
#[macro_export]
macro_rules! phase_span {
    ($kind:ident) => {
        let _span = $crate::observe::phase_trace::Span::new($crate::observe::phase_trace::$kind);
    };
    ($kind:ident, $aux:expr) => {
        let _span =
            $crate::observe::phase_trace::Span::with($crate::observe::phase_trace::$kind, $aux);
    };
    (let $name:ident = $kind:ident) => {
        let $name = $crate::observe::phase_trace::Span::new($crate::observe::phase_trace::$kind);
    };
}

#[cfg(not(feature = "phase-trace"))]
#[macro_export]
macro_rules! phase_span {
    ($($tokens:tt)*) => {};
}

#[cfg(feature = "phase-trace")]
#[macro_export]
macro_rules! phase_span_end {
    ($name:ident) => {
        drop($name);
    };
}

#[cfg(not(feature = "phase-trace"))]
#[macro_export]
macro_rules! phase_span_end {
    ($name:ident) => {};
}

#[cfg(not(feature = "phase-trace"))]
#[inline(always)]
pub fn set_worker(_index: usize) {}

#[cfg(not(feature = "phase-trace"))]
#[inline(always)]
pub fn dump() {}

#[cfg(feature = "phase-trace")]
pub use active::*;

#[cfg(feature = "phase-trace")]
mod active {
    use std::cell::Cell;
    use std::sync::Mutex;

    pub const LEVEL: u8 = 1;
    pub const CHUNK: u8 = 2;
    pub const READ: u8 = 3;
    pub const PREP_FILTER: u8 = 4;
    pub const RUN: u8 = 5;
    pub const PUBLISH_PENDING: u8 = 8;
    pub const MERGE_CHUNK: u8 = 9;
    pub const SEEN_JOIN: u8 = 10;
    pub const SWEEP: u8 = 11;
    pub const SEEN_MOVE: u8 = 12;
    pub const JOIN_CAND: u8 = 13;
    pub const JOIN_TRIM: u8 = 14;
    pub const CONFIRM: u8 = 15;
    pub const CONFIRM_A: u8 = 16;
    pub const GC: u8 = 18;
    pub const LEVEL_END: u8 = 19;
    pub const WRITER_FINISH: u8 = 20;
    pub const RAM_MERGE: u8 = 21;
    pub const FIT: u8 = 22;
    pub const TO_DISK: u8 = 23;
    pub const W_EXPAND: u8 = 30;
    pub const W_PARK: u8 = 34;

    const THREADS: usize = 128;

    struct Rec {
        t0: u64,
        t1: u64,
        aux: u32,
        kind: u8,
    }

    static BUFFERS: [Mutex<Vec<Rec>>; THREADS] = [const { Mutex::new(Vec::new()) }; THREADS];

    thread_local! {
        static WHO: Cell<usize> = const { Cell::new(0) };
    }

    #[inline]
    fn on() -> bool {
        crate::observe::engine_counters_on()
    }

    pub fn set_worker(index: usize) {
        WHO.with(|who| who.set((index + 1).min(THREADS - 1)));
    }

    pub struct Span {
        kind: u8,
        aux: u32,
        t0: u64,
        live: bool,
    }

    impl Span {
        #[inline]
        pub fn new(kind: u8) -> Self {
            Self::with(kind, 0)
        }

        #[inline]
        pub fn with(kind: u8, aux: u32) -> Self {
            let live = on();
            Self {
                kind,
                aux,
                t0: if live {
                    crate::observe::engine_now_ns()
                } else {
                    0
                },
                live,
            }
        }
    }

    impl Drop for Span {
        fn drop(&mut self) {
            if !self.live {
                return;
            }
            let rec = Rec {
                t0: self.t0,
                t1: crate::observe::engine_now_ns(),
                aux: self.aux,
                kind: self.kind,
            };
            let who = WHO.with(Cell::get);
            BUFFERS[who]
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner())
                .push(rec);
        }
    }

    pub fn dump() {
        if !on() {
            return;
        }
        let mut rows: Vec<[u64; 5]> = Vec::new();
        for (who, buffer) in BUFFERS.iter().enumerate() {
            let mut buffer = buffer
                .lock()
                .unwrap_or_else(|poisoned| poisoned.into_inner());
            rows.extend(
                buffer
                    .drain(..)
                    .map(|r| [r.kind as u64, who as u64, r.t0, r.t1, r.aux as u64]),
            );
        }
        crate::observe::engine_event(
            "phase_trace",
            || serde_json::json!({ "records": rows.len(), "unit": "ns", "row": "kind,who,t0,t1,aux" }),
        );
        for part in rows.chunks(4000) {
            crate::observe::engine_event("phase_spans", || serde_json::json!({ "rows": part }));
        }
    }
}
