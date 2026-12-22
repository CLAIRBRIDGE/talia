use super::cut_parts::Cut;
use super::*;

pub(super) struct Tally {
    id: u32,
    fresh: u32,
    mask: u64,
}

#[derive(Default)]
pub(super) struct WorkerTally {
    rows: Vec<Tally>,
    big: Vec<(u32, u32)>,
    site_rows: super::cut_parts::SiteRows,
    scratch: Option<SiteCounts>,
    pub(super) ns: u64,
    pub(super) progress: (u32, u32),
    pub(super) check_error: Option<usize>,
}

impl WorkerTally {
    pub(super) fn take_scratch(&mut self, explorer: &Explorer<'_>) -> SiteCounts {
        self.scratch
            .take()
            .unwrap_or_else(|| SiteCounts::new(explorer))
    }

    pub(super) fn sites_done(
        &mut self,
        key: usize,
        mut own: SiteCounts,
        counts: &mut SiteCounts,
        timed: bool,
    ) {
        let started = timed.then(crate::clock::Instant::now);
        self.site_rows.take_delta(key, &mut own, counts);
        self.scratch = Some(own);
        if let Some(started) = started {
            self.ns += started.elapsed().as_nanos() as u64;
        }
    }

    pub(super) fn source_open(&mut self, id: usize) {
        crate::ledger_scope!(RenumberCut);
        self.rows.push(Tally {
            id: id as u32,
            fresh: 0,
            mask: 0,
        });
    }

    pub(super) fn fresh(&mut self, id: usize, t: usize) {
        let row = self.rows.last_mut().expect("a source row is open");
        row.fresh += 1;
        if t < 64 {
            row.mask |= 1 << t;
        } else {
            crate::ledger_scope!(RenumberCut);
            self.big.push((id as u32, t as u32));
        }
    }
}

#[derive(Default)]
pub(super) struct CutState {
    start: Option<LevelStart>,
    tally: Vec<Tally>,
    big: Vec<(u32, u32)>,
    sites: super::cut_parts::SiteRows,
    top_ns: u64,
    tally_ns: u64,
    sorted_start: Option<(usize, SiteCounts)>,
    pub(super) sorted_cut: Option<(u32, i64, bool)>,
    pub(super) error_at: Option<(u32, u32)>,
    pub(super) limit_at: Option<(u32, u32)>,
    pub(super) check_errors: Vec<(usize, (u32, u32), RuntimeError)>,
}

struct LevelStart {
    transitions: usize,
    sites: SiteCounts,
}

impl CutState {
    pub(super) fn absorb(&mut self, worker: &mut WorkerTally) {
        crate::ledger_scope!(RenumberCut);
        self.tally.append(&mut worker.rows);
        self.big.append(&mut worker.big);
        self.sites.append(&mut worker.site_rows);
        self.tally_ns += std::mem::take(&mut worker.ns);
    }

    pub(super) fn stats(&self) -> serde_json::Value {
        let tally_bytes = self.tally.capacity() * std::mem::size_of::<Tally>()
            + self.big.capacity() * 8
            + self.sites.len() * 12;
        serde_json::json!({
            "cut_top_ms": crate::observe::ms_of(self.top_ns as f64 / 1e6),
            "cut_tally_cpu_ms": crate::observe::ms_of(self.tally_ns as f64 / 1e6),
            "cut_tally_rows": self.tally.len(),
            "cut_tally_bytes": tally_bytes,
        })
    }

    fn transitions_at(&self, base: usize, cut: Cut) -> usize {
        let mut transitions = base;
        let up_to = if cut.through { cut.t + 1 } else { cut.t };
        for tally in &self.tally {
            let source = tally.id as usize;
            if source < cut.source {
                transitions += tally.fresh as usize;
            } else if source == cut.source && up_to > 0 {
                let below = if up_to >= 64 {
                    u64::MAX
                } else {
                    (1u64 << up_to) - 1
                };
                transitions += (tally.mask & below).count_ones() as usize;
                transitions += self
                    .big
                    .iter()
                    .filter(|(id, t)| *id == tally.id && i64::from(*t) < up_to)
                    .count();
            }
        }
        transitions
    }
}

impl<'model> Search<'_, 'model> {
    pub(super) fn cut_possible(&self) -> bool {
        self.renum.is_some()
    }

    pub(super) fn limit_deferred(&self) -> bool {
        self.renum.is_some()
            && (self.limit.is_some()
                || self
                    .options
                    .budget
                    .as_ref()
                    .is_some_and(|budget| budget.state_cap().is_some()))
    }

    pub(super) fn note_level_start(&self, shared: &mut Shared<'model>) {
        if !self.cut_possible() {
            return;
        }
        let started = self.seen.diag.then(crate::clock::Instant::now);
        shared.joined.cut = CutState {
            start: Some(LevelStart {
                transitions: shared.graph.transitions,
                sites: shared.graph.transitions_by_site.clone(),
            }),
            top_ns: started.map_or(0, |started| started.elapsed().as_nanos() as u64),
            ..CutState::default()
        };
    }

    pub(super) fn cut_level(
        &self,
        shared: &mut Shared<'model>,
        pending: &mut [Vec<PendingState>],
        parts: &mut [Vec<FrontierEntry<'model>>],
        start: usize,
        keys: &[u64],
        perm: &renumber::Perm,
    ) -> Result<(), RuntimeError> {
        if !self.cut_possible() {
            return Ok(());
        }
        crate::ledger_scope!(RenumberCut);
        self.place_check_errors_at_winners(shared, start, keys);
        let traced = self.trace_level_start(shared.joined.cut.error_at);
        let stop = self.first_stopping_record().map(|(source, t)| Cut {
            source: source as usize,
            t,
            through: true,
        });
        let error = shared.joined.cut.error_at.take().map(|(source, done)| Cut {
            source: source as usize,
            t: i64::from(done),
            through: false,
        });
        self.stop_at_error_place(error);
        let used = self
            .options
            .budget
            .as_ref()
            .map_or(0, |budget| budget.state_checkpoint() as usize);
        let budget_room = self
            .options
            .budget
            .as_ref()
            .and_then(|budget| budget.state_cap())
            .map(|cap| (cap as usize).saturating_sub(used));
        let limit_room = self
            .limit
            .map(|limit| limit.max_states.saturating_sub(start));
        let room = match (budget_room, limit_room) {
            (Some(left), Some(right)) => Some(left.min(right)),
            (left, right) => left.or(right),
        };
        let over = room.filter(|room| keys.len() > *room);
        let id_room = crate::explore::id_limit::max_ids().saturating_sub(start);
        let id_over = (keys.len() > id_room).then_some(id_room);
        let mut sorted: Vec<u64> = Vec::new();
        if stop.is_some() || error.is_some() || over.is_some() || id_over.is_some() {
            sorted = keys.to_vec();
            sorted.sort_unstable();
        }
        let limit = over.map(|room| {
            let (source, t) = renumber::split_key(sorted[room]);
            Cut {
                source,
                t: i64::from(t),
                through: false,
            }
        });
        let (stop, by_limit) = match (stop, limit) {
            (Some(stop), Some(limit)) => {
                if (stop.source as i64, stop.t) < (limit.source as i64, limit.t) {
                    (Some(stop), false)
                } else {
                    (Some(limit), true)
                }
            }
            (stop, limit) => (stop.or(limit), limit.is_some()),
        };
        let (cut, by_limit) = match (stop, error) {
            (Some(stop), Some(error))
                if (error.source as i64, error.t) < (stop.source as i64, stop.t) =>
            {
                (Some(error), false)
            }
            (None, Some(error)) => (Some(error), false),
            (stop, _) => (stop, by_limit),
        };
        let id_cut = id_over.map(|room| {
            let (source, t) = renumber::split_key(sorted[room]);
            Cut {
                source,
                t: i64::from(t),
                through: false,
            }
        });
        let (cut, by_limit, by_ids) = match (cut, id_cut) {
            (Some(cut), Some(ids)) if (ids.source as i64, ids.t) < (cut.source as i64, cut.t) => {
                (Some(ids), false, true)
            }
            (None, Some(ids)) => (Some(ids), false, true),
            (cut, _) => (cut, by_limit, false),
        };
        let kept_all = keys.len();
        if let Some(cut) = cut {
            self.drop_error_after(shared, error, cut);
        }
        let deferred = self.limit_deferred();
        let Some(cut) = cut else {
            if let Some(budget) = &self.options.budget
                && deferred
            {
                budget.restore_state_checkpoint((used + kept_all) as u64);
            }
            self.trace_budget(start, kept_all);
            self.trace_level_end(traced, shared, kept_all, kept_all, None);
            return Ok(());
        };
        let kept = sorted.partition_point(|key| {
            let (source, t) = renumber::split_key(*key);
            cut.keeps(source, i64::from(t))
        });
        let end = start + kept;
        for part in pending.iter_mut() {
            part.retain(|stored| stored.id < end);
        }
        for part in parts.iter_mut() {
            part.retain(|entry| entry.0 < end);
        }
        let joined = &mut shared.joined;
        joined.action_stopped.retain(|id| perm.map(*id) < end);
        joined.constraint_stopped.retain(|id| perm.map(*id) < end);
        joined
            .constraint_failures
            .retain(|(id, _)| perm.map(*id) < end);
        self.retain_records(&mut |record| cut.keeps(record.key.0 as usize, record.key.1));
        self.next_id.store(end, Ordering::Relaxed);
        self.recount(shared, cut)?;
        let by = super::stop_trace::cut_by(by_limit, by_ids, error, cut);
        self.trace_level_end(traced, shared, kept_all, kept, Some((cut, by)));
        if by_limit {
            shared.graph.incomplete = true;
            self.stopped.store(true, Ordering::Relaxed);
        }
        if by_ids {
            let message = crate::explore::id_limit::too_many_states();
            shared
                .graph
                .error
                .get_or_insert(engine_error(self.explorer, message));
            self.stopped.store(true, Ordering::Relaxed);
        }
        if let Some(budget) = &self.options.budget {
            let counted = if deferred {
                used + kept
            } else {
                used.saturating_sub(kept_all - kept)
            };
            budget.restore_state_checkpoint(counted as u64);
            if by_limit {
                let _ = budget.take_state();
            }
        }
        self.trace_budget(start, kept);
        crate::observe::engine_event("renumber_cut", || {
            serde_json::json!({
                "start": start, "states": kept_all, "kept": kept,
                "source": cut.source, "t": cut.t, "through": cut.through,
                "by": if by_limit { "limit" } else if by_ids { "ids" } else { "stop" },
            })
        });
        Ok(())
    }

    pub(super) fn cut_empty_level(&self, shared: &mut Shared<'model>) -> Result<(), RuntimeError> {
        if !self.cut_possible() {
            return Ok(());
        }
        let traced = self.trace_level_start(shared.joined.cut.error_at);
        let error = shared.joined.cut.error_at.take().map(|(source, done)| Cut {
            source: source as usize,
            t: i64::from(done),
            through: false,
        });
        self.stop_at_error_place(error);
        let stop = self.first_stopping_record().map(|(source, t)| Cut {
            source: source as usize,
            t,
            through: true,
        });
        let limit = shared.joined.cut.limit_at.take().map(|(source, t)| Cut {
            source: source as usize,
            t: i64::from(t),
            through: false,
        });
        let Some(cut) = Cut::first(&[error, stop, limit]) else {
            self.trace_level_end(traced, shared, 0, 0, None);
            return Ok(());
        };
        self.drop_error_after(shared, error, cut);
        self.retain_records(&mut |record| cut.keeps(record.key.0 as usize, record.key.1));
        self.recount(shared, cut)?;
        let by = super::stop_trace::cut_by(false, false, error, cut);
        self.trace_level_end(traced, shared, 0, 0, Some((cut, by)));
        crate::observe::engine_event("renumber_cut", || {
            serde_json::json!({
                "states": 0, "kept": 0, "source": cut.source, "t": cut.t, "through": cut.through, "by": "empty level",
            })
        });
        Ok(())
    }

    fn recount(&self, shared: &mut Shared<'model>, cut: Cut) -> Result<(), RuntimeError> {
        let Some(level) = shared.joined.cut.start.take() else {
            return Ok(());
        };
        let transitions = shared.joined.cut.transitions_at(level.transitions, cut);
        let mut counts = SiteCounts::new(self.explorer);
        shared.joined.cut.sites.add_through(cut.source, &mut counts);
        let mut sites = level.sites;
        sites.merge(counts);
        shared.graph.transitions = transitions;
        shared.graph.transitions_by_site = sites;
        Ok(())
    }

    pub(super) fn sorted_cut_possible(&self) -> bool {
        self.renum.is_none() && (self.options.deterministic || self.options.tlc_parity)
    }

    pub(super) fn note_sorted_level_start(&self, shared: &mut Shared<'model>) {
        if !self.sorted_cut_possible() {
            return;
        }
        let cut = &mut shared.joined.cut;
        cut.tally.clear();
        cut.big.clear();
        cut.sites.clear();
        cut.sorted_start = Some((
            shared.graph.transitions,
            shared.graph.transitions_by_site.clone(),
        ));
    }

    pub(super) fn note_limit_refusal(&self, shared: &mut Shared<'model>, position: u32, t: u32) {
        if self.sorted_cut_possible() {
            self.note_sorted_cut(shared, (position, i64::from(t), false));
        } else if self.cut_possible() {
            let at = &mut shared.joined.cut.limit_at;
            *at = Some(at.map_or((position, t), |old| old.min((position, t))));
        }
    }

    pub(super) fn note_stop_applied(&self, shared: &mut Shared<'model>, at: (u32, i64)) {
        self.note_sorted_cut(shared, (at.0, at.1, true));
    }

    pub(super) fn note_sorted_cut(&self, shared: &mut Shared<'model>, cut: (u32, i64, bool)) {
        if !self.sorted_cut_possible() {
            return;
        }
        let at = &mut shared.joined.cut.sorted_cut;
        *at = Some(at.map_or(cut, |old| old.min(cut)));
    }

    pub(super) fn note_stop_key(&self, position: u32, t: i64) {
        let code = ((u64::from(position) << 32) | (t + 1) as u64) + 1;
        let _ = self
            .seen_disk
            .stop_key
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |old| {
                (old == 0 || code < old).then_some(code)
            });
    }

    pub(super) fn publish_stop_key(&self) -> Option<(u32, i64)> {
        if !self.places_errors() || !self.options.stop_at_first {
            return None;
        }
        match self.seen_disk.stop_key.load(Ordering::Relaxed) {
            0 => None,
            code => Some((
                ((code - 1) >> 32) as u32,
                ((code - 1) & 0xffff_ffff) as i64 - 1,
            )),
        }
    }

    pub(super) fn finish_sorted_cut(&self, shared: &mut Shared<'model>) {
        let Some((position, t, through)) = shared.joined.cut.sorted_cut.take() else {
            return;
        };
        let Some((base, mut sites)) = shared.joined.cut.sorted_start.take() else {
            return;
        };
        let cut = Cut {
            source: position as usize,
            t,
            through,
        };
        let transitions = shared.joined.cut.transitions_at(base, cut);
        let rows = &shared.joined.cut.sites;
        rows.add_through(position as usize, &mut sites);
        crate::observe::engine_event("sorted_cut", || {
            serde_json::json!({
                "source": position, "t": t, "transitions": transitions,
                "transitions_before": shared.graph.transitions,
            })
        });
        shared.graph.transitions = transitions;
        shared.graph.transitions_by_site = sites;
    }

    fn trace_budget(&self, start: usize, kept: usize) {
        if let Some(budget) = &self.options.budget {
            crate::observe::engine_event("budget_states", || {
                serde_json::json!({
                    "start": start, "kept": kept, "deferred": self.limit_deferred(),
                    "counted": budget.state_checkpoint(),
                })
            });
        }
    }
}
