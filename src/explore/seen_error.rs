use super::*;

#[derive(Debug)]
pub(in crate::explore) enum SeenError {
    Stopped,
    ConfiguredMemory {
        current: usize,
        extra: usize,
        limit: usize,
    },
    Runtime(Box<RuntimeError>),
    Failure(String),
}

impl From<RuntimeError> for SeenError {
    fn from(error: RuntimeError) -> Self {
        Self::Runtime(Box::new(error))
    }
}

impl From<String> for SeenError {
    fn from(message: String) -> Self {
        Self::Failure(message)
    }
}

impl From<&str> for SeenError {
    fn from(message: &str) -> Self {
        Self::Failure(message.into())
    }
}

impl std::fmt::Display for SeenError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Stopped => f.write_str("seen sweep stopped"),
            Self::ConfiguredMemory { current, extra, .. } => write!(
                f,
                "seen sweep temporary reservation exceeds the memory limit: {current} + {extra} bytes"
            ),
            Self::Runtime(error) => write!(f, "{error}"),
            Self::Failure(message) => f.write_str(message),
        }
    }
}

impl<'model> Search<'_, 'model> {
    pub(in super::super) fn stop_seen(&self, shared: &mut Shared<'model>, error: SeenError) {
        match error {
            SeenError::Stopped => {
                if !self.stop_with_shared(shared) {
                    shared.graph.incomplete = true;
                }
            }
            SeenError::ConfiguredMemory {
                current,
                extra,
                limit,
            } => {
                shared.graph.interrupted = true;
                shared.graph.configured_memory_stop =
                    Some(search_lifecycle::configured_memory_stop(
                        &shared.graph,
                        self.seen,
                        search_lifecycle::Moved {
                            seen_set: Some(self.seen_disk.is_on()),
                            levels: Some(self.disk.is_on()),
                        },
                        shared.frontier_bytes,
                        current,
                        extra,
                        limit,
                    ));
            }
            SeenError::Runtime(error) => {
                if let Some(cause) = error.stop {
                    cause.record(&mut shared.graph);
                } else {
                    shared.graph.error.get_or_insert(*error);
                }
            }
            SeenError::Failure(message) => {
                shared
                    .graph
                    .error
                    .get_or_insert_with(|| engine_error(self.explorer, message));
            }
        }
        self.stopped.store(true, Ordering::Relaxed);
    }
}
