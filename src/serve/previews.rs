use super::*;

#[derive(Default)]
struct Current {
    revision: Option<u64>,
    cancelled: Arc<AtomicBool>,
    payload: Option<Arc<str>>,
}

#[derive(Default)]
pub(super) struct Previews {
    current: Arc<Mutex<Current>>,
}

impl Previews {
    pub(super) fn start(
        &self,
        revision: u64,
        check: impl FnOnce(&AtomicBool) -> Option<String> + Send + 'static,
    ) {
        let cancelled = {
            let mut current = self.current.lock().unwrap();
            if current.revision == Some(revision) {
                return;
            }
            current.cancelled.store(true, Ordering::Release);
            *current = Current {
                revision: Some(revision),
                cancelled: Arc::new(AtomicBool::new(false)),
                payload: None,
            };
            Arc::clone(&current.cancelled)
        };
        let shared = Arc::clone(&self.current);
        thread::spawn(move || {
            let payload = check(&cancelled);
            let mut current = shared.lock().unwrap();
            if current.revision == Some(revision) {
                current.payload = payload.map(Arc::from);
            }
        });
    }

    pub(super) fn clear(&self, revision: u64) {
        let mut current = self.current.lock().unwrap();
        if current.revision != Some(revision) {
            current.cancelled.store(true, Ordering::Release);
            *current = Current {
                revision: Some(revision),
                ..Current::default()
            };
        }
    }

    pub(super) fn payload(&self, revision: u64) -> Option<Arc<str>> {
        let current = self.current.lock().unwrap();
        (current.revision == Some(revision))
            .then(|| current.payload.clone())
            .flatten()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::{atomic::AtomicUsize, mpsc};

    fn wait_for(previews: &Previews, revision: u64) -> Arc<str> {
        for _ in 0..500 {
            if let Some(payload) = previews.payload(revision) {
                return payload;
            }
            thread::sleep(Duration::from_millis(2));
        }
        panic!("no preview of revision {revision}");
    }

    #[test]
    fn two_streams_that_ask_for_one_revision_share_one_check() {
        let previews = Previews::default();
        let runs = Arc::new(AtomicUsize::new(0));
        for _ in 0..2 {
            let runs = Arc::clone(&runs);
            previews.start(7, move |_| {
                runs.fetch_add(1, Ordering::AcqRel);
                Some("seven".into())
            });
        }
        assert_eq!(&*wait_for(&previews, 7), "seven");
        assert_eq!(runs.load(Ordering::Acquire), 1);
        assert!(previews.payload(8).is_none());
    }

    #[test]
    fn a_newer_revision_stops_the_older_check_and_takes_its_place() {
        let previews = Previews::default();
        let (stopped, seen) = mpsc::channel();
        previews.start(1, move |cancelled| {
            while !cancelled.load(Ordering::Acquire) {
                thread::sleep(Duration::from_millis(1));
            }
            stopped.send(()).unwrap();
            Some("late".into())
        });
        previews.start(2, |_| Some("two".into()));
        seen.recv_timeout(Duration::from_secs(2)).unwrap();
        assert_eq!(&*wait_for(&previews, 2), "two");
        assert!(previews.payload(1).is_none());
    }

    #[test]
    fn a_source_without_a_model_has_no_preview() {
        let previews = Previews::default();
        previews.start(1, |_| Some("one".into()));
        wait_for(&previews, 1);
        previews.clear(2);
        assert!(previews.payload(1).is_none());
        assert!(previews.payload(2).is_none());
    }
}
