use super::*;
use crate::explore::worker_panic::LockAny;

pub(super) const POISON_MARK: u64 = u64::MAX;

#[derive(Default)]
pub(super) struct Poison {
    pub(super) counts: (AtomicU64, AtomicU64),
    sites: Mutex<std::collections::BTreeMap<String, (u64, u64)>>,
}

impl Drop for ArenaStorage {
    fn drop(&mut self) {
        let (collections, poisoned) = (
            self.poison.counts.0.load(Ordering::Relaxed),
            self.poison.counts.1.load(Ordering::Relaxed),
        );
        let sites = self
            .poison
            .sites
            .lock()
            .map(|sites| sites.clone())
            .unwrap_or_default();
        eprintln!(
            "gc-poison: arena {} collections={collections} poisoned={poisoned}",
            self.id
        );
        if let Some(path) =
            std::env::var_os("TALIA_GC_POISON_COUNTS").filter(|path| !path.is_empty())
        {
            let sites: Vec<_> = sites
                .iter()
                .map(|(site, (c, p))| serde_json::json!({"site": site, "collections": c, "poisoned": p}))
                .collect();
            let line = serde_json::json!({
                "pid": std::process::id(),
                "argv": std::env::args().collect::<Vec<_>>(),
                "arena": self.id,
                "collections": collections,
                "poisoned": poisoned,
                "sites": sites,
            });
            use std::io::Write;
            if let Ok(mut file) = std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(path)
            {
                let _ = file.write_all(format!("{line}\n").as_bytes());
            }
        }
    }
}

impl ArenaStorage {
    pub(in crate::explore) fn note_site(
        &self,
        site: &'static std::panic::Location<'static>,
        before: u64,
    ) {
        let poisoned = self
            .poison
            .counts
            .1
            .load(Ordering::Relaxed)
            .saturating_sub(before);
        let mut sites = self.poison.sites.lock_any();
        let entry = sites
            .entry(format!("{}:{}", site.file(), site.line()))
            .or_default();
        entry.0 += 1;
        entry.1 += poisoned;
    }

    pub(in crate::explore) fn poisoned_so_far(&self) -> u64 {
        self.poison.counts.1.load(Ordering::Relaxed)
    }
}

impl<T> ArenaSlice<'_, T> {
    #[inline]
    #[track_caller]
    pub(super) fn check_not_collected(&self) {
        // SAFETY: a poisoned allocation is never deallocated (`Drop for Allocation`), so its header stays readable.
        if unsafe { (*self.0.as_ptr()).mark.load(Ordering::Relaxed) } == POISON_MARK {
            panic!(
                "read of a collected value: an arena allocation that a value collection freed is read again \
                 (a root missed it); the allocation is at {:p}",
                self.0.as_ptr()
            );
        }
    }
}
