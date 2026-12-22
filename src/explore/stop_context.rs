use super::*;

#[cfg(test)]
#[path = "stop_context_tests.rs"]
mod tests;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum StopCause {
    Budget,
    Timeout,
    Cancelled,
    Duration,
    States,
    Signal,
    Memory,
}

impl StopCause {
    pub(super) fn interrupt() -> Self {
        if trace::stopped_by_memory() {
            Self::Memory
        } else {
            Self::Signal
        }
    }

    pub(super) fn is_clock(self, context: Option<StopContext<'_>>) -> bool {
        match self {
            Self::Timeout => true,
            Self::Budget => context
                .and_then(|stop| stop.budget)
                .and_then(|budget| budget.details())
                .is_some_and(|info| info.budget == "max_millis"),
            _ => false,
        }
    }

    pub(super) fn record(self, graph: &mut Graph<'_>) {
        match self {
            Self::Timeout => graph.timed_out = true,
            Self::Signal | Self::Memory => graph.interrupted = true,
            _ => graph.incomplete = true,
        }
    }

    pub(super) fn error(self) -> RuntimeError {
        RuntimeError {
            stop: Some(self),
            message: String::new(),
            source: Span {
                file: String::new(),
                line: 0,
                column: 0,
                start: 0,
                end: 0,
                node: None,
            },
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct StopContext<'a> {
    pub(super) started: Instant,
    timeout: Option<Duration>,
    budget: Option<&'a crate::budget::Budget>,
    limit: Option<ExploreLimit<'a>>,
}

impl<'a> StopContext<'a> {
    pub(super) fn new(
        options: &'a Options,
        started: Instant,
        limit: Option<ExploreLimit<'a>>,
    ) -> Self {
        Self {
            started,
            timeout: options.timeout,
            budget: options.budget.as_deref(),
            limit,
        }
    }

    pub(super) fn deadline(self) -> Option<Instant> {
        [
            self.timeout.map(|timeout| self.started + timeout),
            self.budget.and_then(|b| b.deadline),
        ]
        .into_iter()
        .flatten()
        .min_by(|a, b| a.partial_cmp(b).unwrap())
    }

    #[inline]
    pub(super) fn cause(self, deadline: Option<Instant>, evaluation: bool) -> Option<StopCause> {
        #[cfg(test)]
        tests::before_poll(self, evaluation);
        if self.budget.is_some_and(|b| b.expired()) {
            return Some(StopCause::Budget);
        }
        let interrupted = if evaluation {
            trace::stop_reaches_evaluation()
        } else {
            trace::interrupted()
        };
        if interrupted {
            return Some(StopCause::interrupt());
        }
        if deadline.is_some_and(|end| Instant::now() >= end) {
            let timed_out = self
                .timeout
                .is_some_and(|timeout| self.started.elapsed() >= timeout);
            return Some(if timed_out {
                StopCause::Timeout
            } else {
                StopCause::Budget
            });
        }
        if let Some(limit) = self.limit {
            if limit.cancelled.load(Ordering::Relaxed) {
                return Some(StopCause::Cancelled);
            }
            if self.started.elapsed() >= limit.max_duration {
                return Some(StopCause::Duration);
            }
        }
        None
    }

    pub(super) fn state_limit(self, states: usize) -> Option<StopCause> {
        self.limit
            .filter(|limit| states >= limit.max_states)
            .map(|_| StopCause::States)
    }
}

impl Graph<'_> {
    pub(super) fn record_evaluation_stop(&mut self) {
        if let Some(cause) = self.error.as_ref().and_then(|e| e.stop) {
            self.error = None;
            self.error_rank = None;
            cause.record(self);
        }
    }
}

impl<'a> Explorer<'a> {
    #[inline]
    pub(super) fn poll_stop(&self) -> Result<(), RuntimeError> {
        if let Some(stop) = self.stop
            && let Some(cause) = stop.cause(stop.deadline(), true)
        {
            return Err(cause.error());
        }
        Ok(())
    }

    #[inline]
    pub(super) fn poll_work(&self) -> Result<(), RuntimeError> {
        thread_local! { static WORK: std::cell::Cell<u8> = const { std::cell::Cell::new(0) }; }
        if WORK.with(|work| {
            let n = work.get();
            work.set(n.wrapping_add(1));
            n & 63 == 0
        }) {
            self.poll_stop()?;
        }
        Ok(())
    }

    pub(super) fn integer_set(&self, start: i64, end: i64) -> Result<ValueSet<'a>, RuntimeError> {
        let mut values = Vec::with_capacity((start..=end).size_hint().0.min(4096));
        for value in start..=end {
            self.poll_work()?;
            values.push(Value::Int(value));
        }
        Ok(ValueSet::from_sorted_interned(self.arena.values(values)))
    }
}
