use super::*;

pub(super) struct RecentClock {
    pub(super) inserts: AtomicU64,
    pub(super) period: AtomicU64,
}

impl RecentClock {
    pub(super) fn new() -> Self {
        Self {
            inserts: AtomicU64::new(0),
            period: AtomicU64::new(1),
        }
    }

    pub(super) fn limit(&self) -> u64 {
        self.period.load(Ordering::Acquire).saturating_mul(23)
    }

    pub(super) fn note(&self) {
        self.publish(1);
    }

    pub(super) fn note_buffered(&self, pending: &mut u64) {
        *pending += 1;
        let quantum = self.period.load(Ordering::Acquire).clamp(1, 4096);
        if *pending >= quantum {
            self.flush(pending);
        }
    }

    pub(super) fn flush(&self, pending: &mut u64) {
        let count = std::mem::take(pending);
        if count != 0 {
            self.publish(count);
        }
    }

    pub(super) fn publish(&self, count: u64) {
        let limit = self.limit();
        let _ = self
            .inserts
            .try_update(Ordering::AcqRel, Ordering::Acquire, |n| {
                Some(n.saturating_add(count).min(limit))
            });
    }

    pub(super) fn epoch(&self) -> u8 {
        let period = self.period.load(Ordering::Acquire).max(1);
        40 + (self.inserts.load(Ordering::Acquire) / period).min(23) as u8
    }

    pub(super) fn due(&self) -> bool {
        self.inserts.load(Ordering::Acquire) >= self.limit()
    }

    pub(super) fn reset(&self, period: usize) {
        self.period.store(
            u64::try_from(period.max(1)).unwrap_or(u64::MAX),
            Ordering::Release,
        );
        self.inserts.store(0, Ordering::Release);
    }
}

pub(super) fn rebased_epoch(now: u8, stamp: u8) -> u8 {
    40 - now.saturating_sub(stamp).min(40)
}
