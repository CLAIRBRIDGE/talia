use super::*;

enum Point {
    Batch(usize),
    Publication(usize),
    LevelEnd(usize),
    Finish(usize),
}

static LEVEL_ENDS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static LEVEL_END_POLLS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static FINISH_POLLS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

pub(super) struct Seams {
    cancel: Option<usize>,
    minimum_states: usize,
    pub cache_lengths: bool,
    pub expansion_events: bool,
    resource: Option<(Point, String)>,
    second_level_end: Option<usize>,
}

impl Seams {
    pub fn get() -> &'static Self {
        static SETTINGS: std::sync::OnceLock<Seams> = std::sync::OnceLock::new();
        SETTINGS.get_or_init(|| {
            let count = |name| crate::test_hook::var(name).ok()?.parse::<usize>().ok();
            let resource = || {
                let kind = crate::test_hook!("RESOURCE_STOP_KIND").ok()?;
                let point = if let Some(states) =
                    count(crate::test_hook!(name "RESOURCE_STOP_IN_PUBLICATION"))
                {
                    Point::Publication(states)
                } else if let Some(level) =
                    count(crate::test_hook!(name "RESOURCE_STOP_IN_LEVEL_END"))
                {
                    Point::LevelEnd(level)
                } else if let Some(poll) = count(crate::test_hook!(name "RESOURCE_STOP_IN_FINISH"))
                {
                    Point::Finish(poll)
                } else {
                    Point::Batch(count(crate::test_hook!(name "RESOURCE_STOP_AFTER_BATCH"))?)
                };
                Some((point, kind))
            };
            Seams {
                cancel: count(crate::test_hook!(name "STOP_AFTER_PUBLICATION_BATCH")),
                minimum_states: count(crate::test_hook!(name "RESOURCE_STOP_MIN_STATES"))
                    .unwrap_or(0),
                cache_lengths: crate::test_hook!(os "PUBLICATION_CACHES").is_some(),
                expansion_events: crate::test_hook!(os "EXPANSION_BATCH_SOURCES").is_some(),
                resource: resource(),
                second_level_end: count(
                    crate::test_hook!(name "RESOURCE_STOP_IN_SECOND_LEVEL_END"),
                ),
            }
        })
    }

    pub fn cancel_after(&self, published: usize) -> bool {
        self.cancel.is_some_and(|limit| published >= limit)
    }

    pub fn publication(&self, states: usize) -> bool {
        matches!(&self.resource, Some((Point::Publication(at), _)) if states >= *at)
    }

    pub fn level_end_started(&self) {
        if matches!(&self.resource, Some((Point::LevelEnd(_), _))) {
            LEVEL_ENDS.fetch_add(1, Ordering::Relaxed);
            LEVEL_END_POLLS.store(0, Ordering::Relaxed);
        }
    }

    pub fn level_end_poll(&self) -> bool {
        let Some((Point::LevelEnd(at), _)) = &self.resource else {
            return false;
        };
        let polls = LEVEL_END_POLLS.fetch_add(1, Ordering::Relaxed) + 1;
        let level = LEVEL_ENDS.load(Ordering::Relaxed);
        (level == *at || self.second_level_end == Some(level)) && polls >= 2
    }

    pub fn finish_poll(&self) -> bool {
        let Some((Point::Finish(at), _)) = &self.resource else {
            return false;
        };
        FINISH_POLLS.fetch_add(1, Ordering::Relaxed) + 1 >= *at
    }

    pub fn batch(&self, published: usize, states: usize) -> bool {
        states >= self.minimum_states
            && matches!(&self.resource, Some((Point::Batch(at), _)) if published == *at)
    }

    pub fn stop(
        &self,
        explorer: &Explorer<'_>,
        graph: &mut Graph<'_>,
        options: &Options,
        started: Instant,
        limit: Option<ExploreLimit<'_>>,
        point: &str,
    ) {
        let Some((_, kind)) = &self.resource else {
            return;
        };
        crate::observe::engine_event(
            "ordered_resource_stop",
            || serde_json::json!({ "point": point, "kind": kind, "states": graph.states.len() }),
        );
        match kind.as_str() {
            "timeout" => {
                graph.deadline = Some(Instant::now());
                let mut expired = options.clone();
                expired.timeout = Some(Duration::ZERO);
                search_lifecycle::check_stop(graph, &expired, started, limit, false);
                return;
            }
            "memory" => {
                trace::stop_for_memory("memory limit reached at publication boundary".into());
            }
            #[cfg(unix)]
            "interrupt" => {
                // SAFETY: the command installed its signal handler before this search.
                unsafe {
                    libc::raise(libc::SIGINT);
                }
            }
            #[cfg(unix)]
            "sigterm" => {
                // SAFETY: as for "interrupt"; the same handler takes SIGTERM.
                unsafe {
                    libc::raise(libc::SIGTERM);
                }
            }
            "cut" => return,
            "disk" | "transient" => {
                let message = if kind == "disk" {
                    "spill disk limit reached at publication boundary"
                } else {
                    "memory limit reached at publication boundary"
                };
                if graph.error.is_none() {
                    graph.error = Some(engine_error(explorer, message.into()));
                }
            }
            "max-millis" => {
                if let Some(budget) = &options.budget {
                    budget.test_expire_time_budget();
                }
            }
            _ => return,
        }
        search_lifecycle::check_stop(graph, options, started, limit, false);
    }
}
