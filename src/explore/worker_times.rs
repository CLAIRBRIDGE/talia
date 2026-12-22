use super::*;

#[derive(Default)]
pub(in super::super) struct WorkerTimes {
    pub on: bool,
    pub decode: u64,
    pub succ: u64,
    pub prepare: u64,
    pub admit: u64,
    pub publish: u64,
    pub check: u64,
    pub merge: u64,
    pub call: u64,
    pub iter_rest: u64,
    pub fetch: u64,
    pub loop_tail: u64,
    pub tail: u64,
    pub cpu_start: u64,
    pub cpu: u64,
}

#[cfg(unix)]
pub(in super::super) fn thread_cpu_ns() -> u64 {
    let mut time = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: clock_gettime writes the timespec that it is given.
    let result = unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, &mut time) };
    if result == 0 {
        time.tv_sec as u64 * 1_000_000_000 + time.tv_nsec as u64
    } else {
        0
    }
}

#[cfg(not(unix))]
pub(in super::super) fn thread_cpu_ns() -> u64 {
    0
}

#[inline(always)]
pub(in super::super) fn ticks() -> u64 {
    #[cfg(target_arch = "x86_64")]
    {
        // SAFETY: the counter read has no effect.
        unsafe { std::arch::x86_64::_rdtsc() }
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        static START: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();
        START.get_or_init(Instant::now).elapsed().as_nanos() as u64
    }
}

fn ns_per_tick() -> f64 {
    static RATE: std::sync::OnceLock<f64> = std::sync::OnceLock::new();
    *RATE.get_or_init(|| {
        if !cfg!(target_arch = "x86_64") {
            return 1.0;
        }
        let (started, first) = (Instant::now(), ticks());
        while started.elapsed() < Duration::from_millis(2) {
            std::hint::spin_loop();
        }
        let (elapsed, last) = (started.elapsed(), ticks());
        elapsed.as_nanos() as f64 / last.saturating_sub(first).max(1) as f64
    })
}

impl WorkerTimes {
    #[inline(always)]
    pub(in super::super) fn start(&self) -> Option<u64> {
        self.on.then(ticks)
    }

    #[inline(always)]
    pub(in super::super) fn lap(slot: &mut u64, lap: &mut Option<u64>) {
        if let Some(previous) = *lap {
            let now = ticks();
            *slot += now.saturating_sub(previous);
            *lap = Some(now);
        }
    }
}

#[derive(Default)]
pub(in super::super) struct LevelTimes {
    decode: AtomicU64,
    succ: AtomicU64,
    prepare: AtomicU64,
    admit: AtomicU64,
    publish: AtomicU64,
    check: AtomicU64,
    merge: AtomicU64,
    call: AtomicU64,
    iter_rest: AtomicU64,
    fetch: AtomicU64,
    loop_tail: AtomicU64,
    tail: AtomicU64,
    cpu: AtomicU64,
    span: AtomicU64,
    runs: AtomicU64,
}

impl LevelTimes {
    pub(in super::super) fn add(&self, times: &WorkerTimes, span: u64) {
        let add = |counter: &AtomicU64, ns: u64| counter.fetch_add(ns, Ordering::Relaxed);
        add(&self.decode, times.decode);
        add(&self.succ, times.succ);
        add(&self.prepare, times.prepare);
        add(&self.admit, times.admit);
        add(&self.publish, times.publish);
        add(&self.check, times.check);
        add(&self.merge, times.merge);
        add(&self.call, times.call);
        add(&self.iter_rest, times.iter_rest);
        add(&self.fetch, times.fetch);
        add(&self.loop_tail, times.loop_tail);
        add(&self.tail, times.tail);
        add(&self.cpu, times.cpu);
        add(&self.span, span);
        self.runs.fetch_add(1, Ordering::Relaxed);
    }

    pub(in super::super) fn take_fields(
        &self,
        workers: usize,
        expand: Duration,
    ) -> serde_json::Value {
        let scale = ns_per_tick();
        let take = |counter: &AtomicU64| counter.swap(0, Ordering::Relaxed) as f64 * scale / 1e6;
        let cpu = self.cpu.swap(0, Ordering::Relaxed) as f64 / 1e6;
        let (decode, succ, prepare, admit, publish, check, merge) = (
            take(&self.decode),
            take(&self.succ),
            take(&self.prepare),
            take(&self.admit),
            take(&self.publish),
            take(&self.check),
            take(&self.merge),
        );
        let call = take(&self.call);
        let (iter_rest, fetch, loop_tail, tail) = (
            take(&self.iter_rest),
            take(&self.fetch),
            take(&self.loop_tail),
            take(&self.tail),
        );
        let span = take(&self.span);
        let runs = self.runs.swap(0, Ordering::Relaxed);
        let total = workers as f64 * crate::observe::ms(expand);
        let inside = decode + succ + prepare + admit + publish + check;
        let named = inside + merge + iter_rest + fetch + loop_tail + tail;
        let expand_rest = (call - inside - iter_rest - tail).max(0.0);
        let loop_rest = (span - merge - call - fetch - loop_tail).max(0.0);
        let park = (total - span).max(0.0);
        let unnamed = (span - named).max(0.0);
        let r = |value: f64| crate::observe::ms_of(value);
        serde_json::json!({
            "workers": workers,
            "expand_runs": runs,
            "worker_ms": r(total),
            "worker_decode_ms": r(decode),
            "worker_succ_ms": r(succ),
            "worker_prepare_ms": r(prepare),
            "worker_admit_ms": r(admit),
            "worker_publish_ms": r(publish),
            "worker_check_ms": r(check),
            "worker_merge_ms": r(merge),
            "worker_cpu_ms": r(cpu),
            "worker_off_cpu_ms": r((span - cpu).max(0.0)),
            "worker_park_ms": r(park),
            "worker_iter_rest_ms": r(iter_rest),
            "worker_fetch_ms": r(fetch),
            "worker_loop_tail_ms": r(loop_tail),
            "worker_tail_ms": r(tail),
            "worker_expand_rest_ms": r(expand_rest),
            "worker_loop_rest_ms": r(loop_rest),
            "worker_unnamed_ms": r(unnamed),
            "worker_unnamed_pct": r(if total > 0.0 { 100.0 * unnamed / total } else { 0.0 }),
        })
    }
}

impl<'model> Search<'_, 'model> {
    pub(in super::super) fn memory_events_at_level(&self, shared: &Shared<'model>) {
        if !self.seen.diag {
            return;
        }
        memory::measure_evaluator_caches(self.explorer);
        let (graph, frontier, limit) = (&shared.graph, shared.frontier_bytes, self.memory_limit);
        memory::print_memory_diag(graph, self.seen, frontier, limit);
        memory::print_memory_high(graph, self.seen, frontier, limit);
    }

    pub(in super::super) fn add_worker_fields(
        &self,
        event: &mut serde_json::Value,
        expand: Duration,
    ) {
        if self.options.disabled_optimizations.worker_timers {
            return;
        }
        let fields = self
            .disk
            .worker_times()
            .take_fields(self.options.workers, expand);
        if let (Some(map), serde_json::Value::Object(worker)) = (event.as_object_mut(), fields) {
            map.extend(worker);
        }
    }
}
