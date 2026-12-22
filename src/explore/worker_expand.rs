use super::*;
use crate::explore::worker_panic::LockAny;

impl<'model> Search<'_, 'model> {
    pub(super) fn direct_filter_no(&self) -> bool {
        self.options.seen_filter_direct
            && !self.discovery()
            && !self.options.disabled_optimizations.seen_filter_direct
    }
    pub(super) fn expand(
        &self,
        (id, position): (usize, usize),
        filter: Option<&seen::ChunkFilter>,
        encoded: &EncodedState,
        values: Option<&State<'model>>,
        counts: &mut SiteCounts,
        next: &mut Vec<FrontierEntry<'model>>,
        transition_count: &mut usize,
        scratch: &mut WorkerScratch<'model>,
        store: &mut WorkerStore<'model>,
    ) -> Result<(), RuntimeError> {
        let mut lap = store.times.start();
        let mut decoded = None;
        let state = match values {
            Some(values) => values,
            None => decoded.insert(encoded.decode_in(self.explorer)),
        };
        let keep_values = self.keep_values.load(Ordering::Relaxed);
        let mut environment = self.explorer.scenario_environment(self.scenario)?;
        WorkerTimes::lap(&mut store.times.decode, &mut lap);
        let sites_tally = self.sorted_cut_possible() || self.cut_possible();
        let mut own = sites_tally.then(|| store.tally.take_scratch(self.explorer));
        let key = self.record_position(id, position);
        store.tally.progress = (key as u32, 0);
        let trace = super::stop_trace::on(self);
        if trace {
            super::stop_trace::source(key as u32);
        }
        let generated = self.explorer.successors_into(
            self.scenario,
            state,
            Some(own.as_mut().unwrap_or(counts)),
            &mut scratch.transitions,
        );
        if let Some(own) = own {
            store.tally.sites_done(key, own, counts, store.times.on);
        }
        generated?;
        crate::explore::id_limit::successors_of_one_state(scratch.transitions.len())
            .map_err(|error| engine_error(self.explorer, error))?;
        WorkerTimes::lap(&mut store.times.succ, &mut lap);
        if !transitions::has_step(&scratch.transitions) {
            self.record_deadlock(id, position);
        }
        scratch.destinations.clear();
        scratch.exact_destinations.clear();
        scratch.destinations.reserve(scratch.transitions.len());
        let tallying = sites_tally;
        if tallying {
            store.tally.source_open(key);
        }
        let of = scratch.transitions.len();
        let placed = self.places_errors();
        for (t, transition) in scratch.transitions.drain(..).enumerate() {
            WorkerTimes::lap(&mut store.times.iter_rest, &mut lap);
            if self.should_stop() || (placed && self.past_error_place(key as u32, t as u32)) {
                if trace {
                    super::stop_trace::cut_short(t, of);
                }
                break;
            }
            let prepared = successor::prepare(
                self,
                filter,
                state,
                transition,
                &mut environment,
                &mut scratch.bytes,
                scratch.encoding_memo.as_mut(),
                scratch.encoding_deferred,
            )?;
            WorkerTimes::lap(&mut store.times.prepare, &mut lap);
            let Some(mut successor) = prepared else {
                let mut shared = self.shared.lock_any();
                if !self.stop_with_shared(&mut shared) {
                    shared.graph.incomplete = true;
                    self.stopped.store(true, Ordering::Relaxed);
                }
                break;
            };
            let (token, new) = match &successor.claim {
                successor::Claim::Entry(claim) => {
                    #[cfg(feature = "spec-trace")]
                    let atomic = crate::spec_trace::atomic_section();
                    let new = claim.reserve();
                    spec_step!("seen_entry_reserve", won = new);
                    #[cfg(feature = "spec-trace")]
                    drop(atomic);
                    (Arc::as_ptr(claim) as usize as u128, new)
                }
                successor::Claim::Flat { won, .. } => (seen::fp_word(successor.fingerprint), *won),
                successor::Claim::Seen => (seen::fp_word(successor.fingerprint), false),
                successor::Claim::GuessNo if self.direct_filter_no() => {
                    let admitted = self
                        .seen
                        .claim_filter_no(
                            successor.fingerprint,
                            (u32::MAX, u32::MAX),
                            &|| Ok(u64::MAX),
                            &mut store.recent_age_pending,
                        )
                        .map_err(|error| engine_error(self.explorer, error))?;
                    if matches!(admitted, visited::RecentAdmission::PendingNew(_)) {
                        self.disk.count_bytes(std::mem::size_of::<Fingerprint>());
                    }
                    (
                        seen::fp_word(successor.fingerprint),
                        matches!(admitted, visited::RecentAdmission::PendingNew(_)),
                    )
                }
                successor::Claim::Guess | successor::Claim::GuessNo => {
                    let admitted = if self.options.disabled_optimizations.candidate_dedupe {
                        self.seen
                            .recent_issue(successor.fingerprint, &|| {
                                self.seen_disk.candidate_token()
                            })
                            .map(visited::RecentAdmission::Candidate)
                    } else if matches!(successor.claim, successor::Claim::GuessNo) {
                        self.seen.claim_filter_no(
                            successor.fingerprint,
                            (position as u32, t as u32),
                            &|| self.seen_disk.candidate_token(),
                            &mut store.recent_age_pending,
                        )
                    } else if let Some(key) = &successor.key {
                        self.seen.recent_admit_buffered(
                            successor.fingerprint,
                            key,
                            position as u32,
                            t as u32,
                            &|| self.seen_disk.candidate_token(),
                            &mut store.recent_age_pending,
                        )
                    } else {
                        self.seen.flat_admit_buffered(
                            successor.fingerprint,
                            position as u32,
                            t as u32,
                            &|| self.seen_disk.candidate_token(),
                            &mut store.recent_age_pending,
                        )
                    }
                    .map_err(|error| engine_error(self.explorer, error))?;
                    if let visited::RecentAdmission::Candidate(token)
                    | visited::RecentAdmission::PendingNew(token) = admitted
                    {
                        let cand = seen::Cand {
                            fp: seen::fp_word(successor.fingerprint),
                            position: position as u32,
                            t: t as u32,
                            token,
                            key: self.seen.is_exact().then(|| {
                                successor.key.as_ref().expect("exact candidate key").clone()
                            }),
                        };
                        let allocated =
                            if matches!(admitted, visited::RecentAdmission::PendingNew(_)) {
                                store.candidates.push_absent(cand)
                            } else {
                                store.candidates.push(cand)
                            };
                        self.disk.count_bytes(allocated);
                    }
                    (seen::fp_word(successor.fingerprint), false)
                }
            };
            WorkerTimes::lap(&mut store.times.admit, &mut lap);
            let lowered = self.offer_key(id, t, &successor, new, store);
            if lowered && !new {
                self.offer_view_state(
                    id,
                    t,
                    state,
                    &mut successor,
                    scratch.encoding_memo.as_mut(),
                    &scratch.bytes,
                    store,
                );
            }
            let new_id = if new {
                if !successor.stopped && successor.encoded.is_none() {
                    successor.encoded = Some(
                        scratch
                            .encoding_memo
                            .as_mut()
                            .expect("deferred encoding uses a memo")
                            .materialize(&scratch.bytes)
                            .settled(),
                    );
                }
                self.store(id, &successor, store, t)
            } else {
                None
            };
            WorkerTimes::lap(&mut store.times.publish, &mut lap);
            if new && new_id.is_none() {
                break;
            }
            let by_key = self.seen.is_exact()
                && matches!(
                    successor.claim,
                    successor::Claim::Seen | successor::Claim::Guess
                );
            if successor.transition.assertion.is_none() {
                let fresh = if by_key {
                    let at = (
                        token,
                        successor
                            .key
                            .as_ref()
                            .expect("exact destination key")
                            .clone(),
                    );
                    let fresh = !scratch.exact_destinations.contains(&at);
                    if fresh {
                        scratch.exact_destinations.push(at);
                    }
                    fresh
                } else {
                    let fresh = !scratch.destinations.contains(&token);
                    if fresh {
                        scratch.destinations.push(token);
                    }
                    fresh
                };
                *transition_count += usize::from(fresh);
                store.tally.progress.1 = t as u32 + 1;
                if tallying && fresh {
                    store.tally.fresh(key, t);
                }
            }
            if let Some(new_id) = new_id {
                if trace {
                    super::stop_trace::transition(t);
                }
                let checked = checks::successor(self, state, &successor.transition);
                match checked {
                    Ok(checked) if self.seen_disk.is_on() || self.renum.is_some() => {
                        if !checked.structural || !checked.properties.is_empty() {
                            self.defer_record(seen::records::Record::new(
                                self.record_position(id, position) as u32,
                                Some(t as u32),
                                new_id,
                                seen::records::Kind::State(checked),
                            ));
                        }
                    }
                    Err(error) if placed => {
                        store.tally.progress = (key as u32, t as u32 + 1);
                        store.tally.check_error = Some(new_id);
                        return Err(error);
                    }
                    other => self.record_checks(new_id, other),
                }
                spec_step!("worker_checks_successor");
            }
            self.push_edge(id, t, state, &successor, store)?;
            checks::step(
                self,
                (id, position, t),
                state,
                encoded,
                &successor,
                &mut environment,
            )?;
            WorkerTimes::lap(&mut store.times.check, &mut lap);
            if let Some(new_id) = new_id
                && !successor.stopped
                && !self.stopped.load(Ordering::Relaxed)
            {
                let values = keep_values.then_some(successor.transition.successor);
                next.push((
                    new_id,
                    successor.encoded.expect("queued successor bytes"),
                    values,
                ));
                spec_step!("worker_search_expand_enqueue", id = new_id);
            }
            spec_step!("worker_search_expand_next");
        }
        WorkerTimes::lap(&mut store.times.iter_rest, &mut lap);
        drop(decoded);
        drop(environment);
        WorkerTimes::lap(&mut store.times.tail, &mut lap);
        spec_step!("worker_search_expand", exit = true, target = -1i64);
        Ok(())
    }
}
