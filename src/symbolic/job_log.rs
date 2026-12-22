use crate::clock::Instant;
use std::sync::atomic::{AtomicU64, Ordering};

static Z3_NS: AtomicU64 = AtomicU64::new(0);
static QUERIES: AtomicU64 = AtomicU64::new(0);
static SENT_BYTES: AtomicU64 = AtomicU64::new(0);

pub(super) fn add_query(z3_ns: u64, sent_bytes: u64) {
    Z3_NS.fetch_add(z3_ns, Ordering::Relaxed);
    QUERIES.fetch_add(1, Ordering::Relaxed);
    SENT_BYTES.fetch_add(sent_bytes, Ordering::Relaxed);
}

fn totals() -> [u64; 3] {
    [&Z3_NS, &QUERIES, &SENT_BYTES].map(|total| total.load(Ordering::Relaxed))
}

pub(super) struct JobEnd {
    property: String,
    kind: String,
    scenario: String,
    started: Instant,
    before: [u64; 3],
}

impl JobEnd {
    pub(super) fn start(job: &crate::artifact::Job) -> Option<Self> {
        crate::observe::engine_log_on().then(|| Self {
            property: job.property.clone(),
            kind: job.kind.clone(),
            scenario: job.scenario.clone(),
            started: Instant::now(),
            before: totals(),
        })
    }
}

impl Drop for JobEnd {
    fn drop(&mut self) {
        let wall = self.started.elapsed();
        let [z3_ns, queries, sent_bytes] = totals();
        let z3_ns = z3_ns.saturating_sub(self.before[0]);
        let wall_ns = wall.as_nanos() as u64;
        crate::observe::engine_event("symbolic_job_end", || {
            serde_json::json!({
                "property": self.property,
                "kind": self.kind,
                "scenario": self.scenario,
                "ms": crate::observe::ms(wall),
                "z3_ms": z3_ns as f64 / 1e6,
                "talia_ms": wall_ns.saturating_sub(z3_ns) as f64 / 1e6,
                "queries": queries.saturating_sub(self.before[1]),
                "sent_bytes": sent_bytes.saturating_sub(self.before[2]),
            })
        });
    }
}
