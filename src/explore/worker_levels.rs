use super::*;
use crate::explore::worker_panic::LockAny;
use crate::spec_trace::spec_step;

impl<'model> Search<'_, 'model> {
    pub(super) fn expand_levels(
        &self,
        mut frontier: Vec<LevelEntry<'model>>,
        expand_parallel: &mut dyn FnMut(LevelWork<'model>, usize) -> LevelWork<'model>,
    ) {
        let search = self;
        let (explorer, seen, limit, options) = (self.explorer, self.seen, self.limit, self.options);
        let _level_live = seen.level_live_charge();
        let mut level = 0;
        let mut on_disk: Option<level_file::LevelFile> = None;
        while (on_disk.is_some() || !frontier.is_empty()) && !search.should_stop() {
            let level_started = seen.diag.then(Instant::now);
            crate::phase_span!(LEVEL, level as u32);
            let compares = (
                seen.disk_compares.load(Ordering::Relaxed),
                seen.disk_compare_ns.load(Ordering::Relaxed),
            );
            let mut frontier_count = frontier.len();
            let sources_end;
            {
                let mut shared = search.shared.lock_any();
                sources_end = shared.graph.states.len();
                if let Some(keys) = &search.renum {
                    keys.begin_level(sources_end);
                    search.note_level_start(&mut shared);
                }
                if super::stop_trace::on(search) {
                    super::stop_trace::level_start(level);
                }
                search.note_sorted_level_start(&mut shared);
                if search_lifecycle::state_limit_reached(limit, shared.graph.states.len()) {
                    shared.graph.incomplete = true;
                    break;
                }
                spec_step!("level_loop_top", exit = false);
                #[cfg(all(feature = "counters", target_os = "linux", target_env = "gnu"))]
                crate::explore::ledger::join_sample(shared.graph.states.len() as u64);
                if on_disk.is_none() {
                    let roots: Vec<&State<'model>> = frontier
                        .iter_mut()
                        .filter_map(|entry| entry.get().2.as_ref())
                        .collect();
                    let fairness = search.fairness_roots();
                    unsafe {
                        search_lifecycle::collect_level_garbage_with_roots(
                            explorer,
                            &shared.graph,
                            &fairness,
                            &roots,
                        );
                    }
                }
                if on_disk.is_none() {
                    search.leave_ram_if_wide(&mut shared, frontier.len());
                }
                if on_disk.is_none()
                    && let Err(error) = search.fit_frontier(&mut shared, &mut frontier)
                {
                    shared.graph.error = Some(engine_error(explorer, error));
                    break;
                }
                if on_disk.is_none() {
                    search.leave_ram_if_spilled(&mut shared);
                }
                if search.stop_with_shared(&mut shared) {
                    break;
                }
                if on_disk.is_none()
                    && shared.graph.spill.is_some()
                    && !options.disabled_optimizations.level_disk
                {
                    let level_entries = std::mem::take(&mut frontier);
                    match search.level_to_disk(&mut shared, level_entries, level) {
                        Ok(file) => on_disk = Some(file),
                        Err(error) => {
                            shared.graph.error = Some(engine_error(explorer, error));
                            break;
                        }
                    }
                }
            }
            let mut parts = disk::LevelParts::default();
            let expand_started = level_started.map(|started| {
                parts.top = started.elapsed();
                Instant::now()
            });
            let mut merge_started = None;
            if on_disk.is_none() {
                on_disk = search.expand_ram_level(
                    std::mem::take(&mut frontier),
                    level,
                    expand_parallel,
                    &mut merge_started,
                );
            }
            if let Some(file) = on_disk.take() {
                frontier_count = frontier_count.max(file.waiting());
                let next = search.expand_disk_level(file, level, expand_parallel);
                let edge_started = expand_started.map(|started| {
                    parts.expand = started.elapsed();
                    Instant::now()
                });
                search.edges_level_end(level, sources_end);
                let lock_started = edge_started.map(|started| {
                    parts.edge_end = started.elapsed();
                    Instant::now()
                });
                let mut shared = search.shared.lock_any();
                if let Some(started) = lock_started {
                    parts.lock = started.elapsed();
                }
                search.level_event(
                    &shared,
                    level,
                    frontier_count,
                    (level_started, None),
                    compares,
                    parts,
                );
                level += 1;
                match next {
                    Some(next) if next.waiting() > 0 && !search.stopped.load(Ordering::Relaxed) => {
                        on_disk = Some(next)
                    }
                    Some(next) => {
                        shared
                            .graph
                            .spill
                            .as_mut()
                            .expect("a spill folder")
                            .release(next.remove());
                        break;
                    }
                    None => break,
                }
                continue;
            }
            let edge_started = expand_started.map(|started| {
                parts.expand = started.elapsed();
                Instant::now()
            });
            search.edges_level_end(level, sources_end);
            let lock_started = edge_started.map(|started| {
                parts.edge_end = started.elapsed();
                Instant::now()
            });
            let mut shared = search.shared.lock_any();
            if let Some(started) = lock_started {
                parts.lock = started.elapsed();
            }
            search.level_event(
                &shared,
                level,
                frontier_count,
                (level_started, merge_started),
                compares,
                parts,
            );
            level += 1;
            let next = std::mem::take(&mut shared.next);
            let Some(next) = search_lifecycle::next_frontier(
                &shared.graph,
                search.stopped.load(Ordering::Relaxed),
                next,
            ) else {
                break;
            };
            frontier = next;
            spec_step!("search_lifecycle_next_frontier", count = frontier.len());
        }
        spec_step!("level_loop_top", exit = true);
    }

    pub(super) fn fit_frontier(
        &self,
        shared: &mut Shared<'model>,
        frontier: &mut [LevelEntry<'model>],
    ) -> Result<(), String> {
        self.fit_frontiers(shared, frontier, &mut [], false)
    }

    pub(super) fn fit_frontiers(
        &self,
        shared: &mut Shared<'model>,
        current: &mut [LevelEntry<'model>],
        next: &mut [LevelEntry<'model>],
        spill_requested: bool,
    ) -> Result<(), String> {
        crate::phase_span!(FIT);
        let Some(limit) = self.memory_limit else {
            return self.maybe_spill(shared, None, false);
        };
        let estimate = |shared: &Shared<'model>| {
            let caches = if self.seen.diag {
                memory::measure_evaluator_caches(self.explorer)
            } else {
                self.explorer.parked_worker_caches_bytes()
            };
            estimated_graph_bytes(&shared.graph, self.seen, shared.frontier_bytes)
                .saturating_add(caches)
        };
        shared.frontier_bytes = frontier::frontier_pair_bytes(current, next, &shared.graph.states);
        let kept = current
            .iter_mut()
            .chain(next.iter_mut())
            .any(|entry| entry.get().2.is_some());
        let mut bytes = (kept || shared.graph.spill.is_none()).then(|| estimate(shared));
        if kept && bytes.is_some_and(|bytes| bytes > limit) {
            for entry in current.iter_mut().chain(next.iter_mut()) {
                entry.get().2 = None;
            }
            self.keep_values.store(false, Ordering::Relaxed);
            shared.frontier_bytes =
                frontier::frontier_pair_bytes(current, next, &shared.graph.states);
            bytes = Some(estimate(shared));
        }
        self.maybe_spill(shared, bytes, spill_requested)
    }

    pub(super) fn expand_level(&self, work: &LevelWork<'model>) {
        crate::phase_span!(W_EXPAND);
        let search = self;
        let explorer = self.explorer;
        explorer.with_worker_caches(|| {
            #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
            let _encoding_scope = diagnostics::Scope::enter(explorer);
            let mut counts = SiteCounts::new(explorer);
            let mut next = Vec::new();
            let mut transitions = 0;
            let parts = search.seen.longest_key.parts();
            let encoding_deferred = parts.is_some()
                && if search.has_constraints {
                    search.symmetry.is_none() && explorer.spec_clauses(search.spec).2.is_none()
                } else {
                    !search.classifies
                };
            let _encoding_charge = parts.map(|parts| {
                let deferred = if encoding_deferred {
                    encoding::parts::Memo::deferred_heap_bytes(
                        parts.arity(),
                        search.classifies && !explorer.no_classification_cache,
                    )
                } else {
                    0
                };
                parts.reserve_cache(encoding::parts::Memo::max_heap_bytes() + deferred)
            });
            let mut scratch = WorkerScratch {
                encoding_memo: parts.map(|_| encoding::parts::Memo::new(explorer.arena)),
                encoding_deferred,
                ..WorkerScratch::default()
            };
            let mut store = WorkerStore::default();
            store.times.on =
                search.seen.diag && !search.options.disabled_optimizations.worker_timers;
            let trace = super::stop_trace::on(search);
            if trace {
                super::stop_trace::worker_start();
            }
            let loop_started = store.times.start();
            let mut lap = loop_started;
            if loop_started.is_some() {
                store.times.cpu_start = disk::thread_cpu_ns();
            }
            let mut exit = "end";
            loop {
                WorkerTimes::lap(&mut store.times.loop_tail, &mut lap);
                let due = if search.should_stop() {
                    Some("stop")
                } else if (search.renum.is_none() || search.disk.is_on())
                    && search.disk.chunk_full()
                {
                    Some("disk chunk")
                } else if search.recent_chunk_full() {
                    Some("recent chunk")
                } else if search.seen_disk.pending_stop() {
                    Some("pending stop")
                } else if search.ram_join_due(work) {
                    Some("ram join")
                } else {
                    None
                };
                if let Some(due) = due {
                    exit = due;
                    break;
                }
                #[cfg(feature = "spec-trace")]
                let atomic = crate::spec_trace::atomic_section();
                let index = work.cursor.fetch_add(1, Ordering::Relaxed);
                let Some(entry) = work.frontier.get(index) else {
                    spec_step!("worker_search_run_fetch", index = index, source = -1i64);
                    break;
                };
                let (id, encoded, values) = entry.take();
                hold_source(search, id);
                let key = search.record_position(id, work.base + index);
                if search.places_errors() && search.past_error_place(key as u32, 0) {
                    continue;
                }
                if crate::explore::worker_panic::test_panic_source() == Some(id) {
                    let _held = search.shared.lock_any();
                    panic!(concat!(
                        "injected worker panic (",
                        crate::test_hook!(name "PANIC_AT_SOURCE"),
                        ")"
                    ));
                }
                WorkerTimes::lap(&mut store.times.fetch, &mut lap);
                if search.renum.is_some() {
                    renumber::stagger(id);
                }
                slow_source(id);
                spec_step!(
                    "worker_search_run_fetch",
                    index = index,
                    source = fingerprint(encoded.as_bytes()).0,
                    id = id,
                );
                #[cfg(feature = "spec-trace")]
                drop(atomic);
                if let Some(probe) = &work.reverse_parents
                    && let Err(error) = probe.before(index)
                {
                    search.fail(engine_error(explorer, error));
                    break;
                }
                let expanded = search.expand(
                    (id, work.base + index),
                    work.filter.as_ref(),
                    &encoded,
                    values.as_ref(),
                    &mut counts,
                    &mut next,
                    &mut transitions,
                    &mut scratch,
                    &mut store,
                );
                WorkerTimes::lap(&mut store.times.call, &mut lap);
                if let Err(error) = expanded {
                    let state = store.tally.check_error.take();
                    let kind = if state.is_some() {
                        super::stop_trace::ErrorKind::Check
                    } else {
                        super::stop_trace::ErrorKind::Expansion
                    };
                    search.fail_at(error, store.tally.progress, kind, state);
                    exit = "error";
                    break;
                }
                if trace {
                    super::stop_trace::source_done();
                }
                if !search.disk.is_on() {
                    crate::memory::record_test_ram_expansion();
                }
                if let Some(probe) = &work.reverse_parents
                    && let Err(error) = probe.after(index, search.seen, &store.candidates)
                {
                    search.fail(engine_error(explorer, error));
                    break;
                }
            }
            WorkerTimes::lap(&mut store.times.loop_tail, &mut lap);
            if trace {
                super::stop_trace::worker_end(
                    search.stopped.load(Ordering::Relaxed)
                        || search.error_place.load(Ordering::Relaxed) != u64::MAX,
                    exit,
                    work.cursor.load(Ordering::Relaxed),
                );
            }
            if let Some(mut memo) = scratch.encoding_memo.take() {
                let parts = parts.expect("D2 search");
                parts.note_examined(memo.examined());
                parts.note_classification(memo.classification_examined());
                memo.report(work.base);
            }
            search.seen.flush_recent_age(&mut store.recent_age_pending);
            search
                .seen_disk
                .hand_edges(std::mem::take(&mut store.edges));
            WorkerTimes::lap(&mut store.times.loop_tail, &mut lap);
            let mut shared = search.shared.lock_any();
            spec_step!("worker_store_merge_worker_lock");
            shared.graph.transitions_by_site.merge(counts);
            shared.graph.transitions += transitions;
            spec_step!("worker_store_merge_worker", count = next.len());
            if !next.is_empty() {
                next.shrink_to_fit();
                shared.next_parts.push(next);
            }
            let mut times = std::mem::take(&mut store.times);
            if loop_started.is_some() {
                times.cpu = disk::thread_cpu_ns().saturating_sub(times.cpu_start);
            }
            search.merge_worker(&mut shared, store);
            WorkerTimes::lap(&mut times.merge, &mut lap);
            if let Some(started) = loop_started {
                search
                    .disk
                    .worker_times()
                    .add(&times, disk::ticks().saturating_sub(started));
            }
            spec_step!("worker_store_merge_worker_unlock");
        })
    }
}

fn hold_source(search: &Search<'_, '_>, source: usize) {
    static HOLD: std::sync::OnceLock<Option<usize>> = std::sync::OnceLock::new();
    let hold = HOLD.get_or_init(|| crate::test_hook!("HOLD_SOURCE").ok()?.parse().ok());
    if *hold != Some(source) {
        return;
    }
    let started = Instant::now();
    let released_by = loop {
        if search.error_place.load(Ordering::Relaxed) != u64::MAX {
            break "place";
        }
        if search.stopped.load(Ordering::Relaxed) {
            break "stop";
        }
        if started.elapsed() >= std::time::Duration::from_secs(5) {
            break "time";
        }
        std::thread::sleep(std::time::Duration::from_millis(1));
    };
    crate::observe::engine_event(
        "test_hold",
        || serde_json::json!({ "source": source, "released_by": released_by }),
    );
}

fn slow_source(source: usize) {
    static SLOW: std::sync::OnceLock<Option<(usize, u64)>> = std::sync::OnceLock::new();
    let slow = SLOW.get_or_init(|| {
        let read = |name: &str| crate::test_hook::var(name).ok();
        Some((
            read(crate::test_hook!(name "SLOW_SOURCE"))?.parse().ok()?,
            read(crate::test_hook!(name "SLOW_SOURCE_US"))?
                .parse()
                .ok()?,
        ))
    });
    if let Some((slow, micros)) = slow
        && source == *slow
    {
        std::thread::sleep(std::time::Duration::from_micros(*micros));
    }
}

impl<'model> Search<'_, 'model> {
    pub(super) fn stop_due(&self) -> bool {
        self.stopped.load(Ordering::Relaxed)
            || search_lifecycle::stop_due(self.options, self.started, self.deadline, self.limit)
    }

    pub(super) fn stop_with_shared(&self, shared: &mut Shared<'model>) -> bool {
        if self.stopped.load(Ordering::Relaxed) {
            return true;
        }
        if self.stop_due() || shared.graph.incomplete {
            if !search_lifecycle::check_stop(
                &mut shared.graph,
                self.options,
                self.started,
                self.limit,
                false,
            ) {
                shared.graph.incomplete = true;
            }
            self.stopped.store(true, Ordering::Relaxed);
            return true;
        }
        false
    }

    pub(super) fn should_stop(&self) -> bool {
        if self.stopped.load(Ordering::Relaxed) {
            return true;
        }
        if search_lifecycle::poll_due() && self.stop_due() {
            return self.stop_with_shared(&mut self.shared.lock_any());
        }
        false
    }
}
