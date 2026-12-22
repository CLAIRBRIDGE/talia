use super::*;
use crate::explore::worker_panic::LockAny;

impl<'model> Search<'_, 'model> {
    #[inline]
    pub(in super::super) fn recent_holds(&self, fp: Fingerprint, key: &EncodedState) -> bool {
        if self.seen.is_exact() {
            self.seen.recent_holds_key(fp, key)
        } else {
            self.seen.flat_recent_holds(fp)
        }
    }

    #[cfg(test)]
    pub(in super::super) fn recent_insert(&self, fp: Fingerprint, key: &EncodedState) {
        self.recent_insert_id(fp, key, visited::NO_ID);
    }

    pub(in super::super) fn recent_insert_id(&self, fp: Fingerprint, key: &EncodedState, id: u32) {
        if self.seen.is_exact() {
            self.seen.recent_insert_key_id(fp, key, id);
        } else {
            self.seen.recent_pin_flat_id(fp, id);
        }
    }

    pub(in super::super) fn reset_recent_headroom(&self) {
        let (cap, headroom) = {
            let files = self.seen_disk.files.lock_any();
            (files.cap, files.headroom)
        };
        let available = cap
            .saturating_sub(headroom)
            .saturating_sub(self.recent_size());
        self.seen.reset_recent_growth();
        self.seen_disk
            .recent_allowance
            .store(available, Ordering::Relaxed);
    }

    pub(in super::super) fn recent_chunk_full(&self) -> bool {
        if !self.seen_disk.is_on() {
            return false;
        }
        let bytes = self.seen.is_exact() && self.options.recent_states.is_none();
        self.seen.recent_age_due()
            || self.seen.recent_growth(bytes)
                > self.seen_disk.recent_allowance.load(Ordering::Relaxed)
    }

    pub(in super::super) fn rebase_recent_age(&self) {
        let cap = self.seen_disk.files.lock_any().cap;
        let epoch = self.seen.recent_age_epoch();
        let basis = if self.seen.is_exact() && self.options.recent_states.is_none() {
            self.seen.recent_len()
        } else {
            cap
        };
        self.seen.recent_age_rebase((basis / 32).max(1));
        crate::observe::engine_event(
            "recent_age_rebase",
            || serde_json::json!({ "period": (basis / 32).max(1), "epoch_before": epoch }),
        );
    }
}
