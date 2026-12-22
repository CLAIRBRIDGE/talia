use super::*;

#[derive(Clone, Copy, Default)]
pub(in super::super) struct LevelParts {
    pub top: Duration,
    pub expand: Duration,
    pub edge_end: Duration,
    pub lock: Duration,
}

pub(in super::super) struct HookTimer<'a>(Option<(Instant, &'a AtomicU64)>);

impl<'a> HookTimer<'a> {
    pub(in super::super) fn push_edge(disk: &'a DiskLevels, on: bool) -> Self {
        Self(on.then(|| (Instant::now(), &disk.edge_push_ns)))
    }

    pub(in super::super) fn state_published(disk: &'a DiskLevels, on: bool) -> Self {
        Self(on.then(|| (Instant::now(), &disk.state_hook_ns)))
    }
}

impl Drop for HookTimer<'_> {
    fn drop(&mut self) {
        if let Some((started, counter)) = self.0 {
            counter.fetch_add(started.elapsed().as_nanos() as u64, Ordering::Relaxed);
        }
    }
}
