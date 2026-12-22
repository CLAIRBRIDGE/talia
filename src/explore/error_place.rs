use super::cut_parts::Cut;
use super::*;
use crate::explore::worker_panic::LockAny;

impl<'model> Search<'_, 'model> {
    pub(super) fn places_errors(&self) -> bool {
        self.cut_possible() || self.sorted_cut_possible()
    }

    pub(super) fn fail_at(
        &self,
        error: RuntimeError,
        at: (u32, u32),
        kind: super::stop_trace::ErrorKind,
        state: Option<usize>,
    ) {
        if error.stop.is_some() || !self.places_errors() {
            self.fail_kind(error, kind, Some(at));
            return;
        }
        let mut shared = self.shared.lock_any();
        if let Some(state) = state {
            shared
                .joined
                .cut
                .check_errors
                .push((state, at, error.clone()));
        }
        self.place_error(&mut shared, error, at, kind);
    }

    pub(super) fn place_error(
        &self,
        shared: &mut Shared<'model>,
        error: RuntimeError,
        at: (u32, u32),
        kind: super::stop_trace::ErrorKind,
    ) {
        let text = super::stop_trace::on(self).then(|| error.to_string());
        let placed = shared.joined.cut.error_at;
        let earlier = placed.is_none_or(|old| at < old);
        shared.joined.cut.error_at = Some(placed.map_or(at, |old| old.min(at)));
        let kept = earlier && (placed.is_some() || shared.graph.error.is_none());
        if kept {
            shared.graph.error = Some(error);
        }
        if self.sorted_cut_possible() {
            self.note_sorted_cut(shared, (at.0, i64::from(at.1), false));
        }
        self.error_place
            .fetch_min(u64::from(at.0) << 32 | u64::from(at.1), Ordering::Relaxed);
        if let Some(text) = text {
            super::stop_trace::error(kind, Some(at), kept, false, &text);
        }
    }

    pub(super) fn past_publish_place(&self, source: usize, t: u32) -> bool {
        self.places_errors() && self.past_error_place(source as u32, t)
    }

    pub(super) fn stop_at_publish_place(&self) {
        let place = self.error_place.load(Ordering::Relaxed);
        self.stop_at_error_place(Some(Cut {
            source: (place >> 32) as usize,
            t: i64::from(place as u32),
            through: false,
        }));
    }

    pub(super) fn drop_error_after(
        &self,
        shared: &mut Shared<'model>,
        error: Option<Cut>,
        cut: Cut,
    ) {
        if error.is_some_and(|error| cut.end() < error.end()) {
            shared.graph.error = None;
        }
    }

    pub(super) fn cut_published_level(
        &self,
        shared: &mut Shared<'model>,
    ) -> Result<(), RuntimeError> {
        if !self.places_errors() {
            return Ok(());
        }
        if self.cut_possible() {
            let stop = shared.joined.cut.error_at.is_some()
                || shared.joined.cut.limit_at.is_some()
                || self.first_stopping_record().is_some();
            return if stop {
                self.cut_empty_level(shared)
            } else {
                Ok(())
            };
        }
        if let Some((source, t)) = self.publish_stop_key() {
            self.note_sorted_cut(shared, (source, t, true));
        }
        let Some((source, t, through)) = shared.joined.cut.sorted_cut else {
            return Ok(());
        };
        let error = shared.joined.cut.error_at.take();
        let cut = Cut {
            source: source as usize,
            t,
            through,
        };
        let placed = error.map(|(source, done)| Cut {
            source: source as usize,
            t: i64::from(done),
            through: false,
        });
        self.drop_error_after(shared, placed, cut);
        let traced = self.trace_level_start(error);
        self.retain_records(&mut |record| cut.keeps(record.key.0 as usize, record.key.1));
        self.finish_sorted_cut(shared);
        let by = super::stop_trace::cut_by(false, false, placed, cut);
        self.trace_level_end(traced, shared, 0, 0, Some((cut, by)));
        self.stop_at_error_place(Some(cut));
        Ok(())
    }

    pub(super) fn place_check_errors_at_winners(
        &self,
        shared: &mut Shared<'model>,
        start: usize,
        keys: &[u64],
    ) {
        for (state, claimed, error) in std::mem::take(&mut shared.joined.cut.check_errors) {
            let Some(&key) = state.checked_sub(start).and_then(|at| keys.get(at)) else {
                continue;
            };
            let (source, t) = renumber::split_key(key);
            let winner = (source as u32, t + 1);
            let cut = &mut shared.joined.cut;
            if winner < claimed && cut.error_at.is_none_or(|old| winner < old) {
                cut.error_at = Some(winner);
                shared.graph.error = Some(error);
                if super::stop_trace::on(self) {
                    super::stop_trace::error_at_winner(state, claimed, winner);
                }
            }
        }
    }

    pub(super) fn past_error_place(&self, source: u32, t: u32) -> bool {
        let place = self.error_place.load(Ordering::Relaxed);
        place != u64::MAX && u64::from(source) << 32 | u64::from(t) >= place
    }

    pub(super) fn stop_at_error_place(&self, error: Option<Cut>) {
        if let Some(error) = error {
            self.error_place.store(u64::MAX, Ordering::Relaxed);
            let set_stop = !self.stopped.swap(true, Ordering::Relaxed);
            if set_stop && super::stop_trace::on(self) {
                super::stop_trace::stop_at_place(error.source, error.t);
            }
        }
    }
}
