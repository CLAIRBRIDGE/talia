use crate::clock::Instant;
use serde::Serialize;
#[cfg(not(target_arch = "wasm32"))]
use std::sync::{Arc, mpsc};
use std::sync::{
    OnceLock,
    atomic::{AtomicU8, AtomicU64, Ordering},
};
use std::time::Duration;

#[derive(Debug)]
pub struct Budget {
    started: Instant,
    pub(crate) deadline: Option<Instant>,
    max_millis: Option<u64>,
    cleanup_deadline: OnceLock<Instant>,
    max_states: Option<u64>,
    states: AtomicU64,
    transitions: AtomicU64,
    constraint_stopped: AtomicU64,
    #[cfg(not(target_arch = "wasm32"))]
    stopped: Arc<AtomicU8>,
    #[cfg(target_arch = "wasm32")]
    stopped: AtomicU8,
    #[cfg(not(target_arch = "wasm32"))]
    deadline_signal: Option<mpsc::Sender<Instant>>,
}
#[derive(Clone, Debug, Serialize)]
pub struct Incomplete {
    pub budget: &'static str,
    pub states: u64,
    pub transitions: u64,
    pub elapsed_ms: u64,
}
impl Budget {
    pub fn max_millis(&self) -> Option<u64> {
        self.max_millis
    }
    pub fn new(max_states: Option<u64>, max_millis: Option<u64>) -> Result<Self, String> {
        if max_states == Some(0) || max_millis == Some(0) {
            return Err("--max-states and --max-millis must be greater than 0".into());
        }
        let started = Instant::now();
        let deadline = max_millis.map(|ms| started + Duration::from_millis(ms));
        let stopped = AtomicU8::new(0);
        #[cfg(not(target_arch = "wasm32"))]
        let stopped = Arc::new(stopped);
        #[cfg(not(target_arch = "wasm32"))]
        let deadline_signal = deadline
            .map(|end| deadline_signal(end, Arc::clone(&stopped)))
            .transpose()?;
        Ok(Self {
            started,
            deadline,
            max_millis,
            cleanup_deadline: OnceLock::new(),
            max_states,
            states: AtomicU64::new(0),
            transitions: AtomicU64::new(0),
            constraint_stopped: AtomicU64::new(0),
            stopped,
            #[cfg(not(target_arch = "wasm32"))]
            deadline_signal,
        })
    }
    pub(crate) fn reserve_cleanup(&self, reserve: Duration) {
        if let Some(total_ms) = self.max_millis {
            let reserved_ms = (reserve.as_millis() as u64).min(total_ms / 4);
            self.cleanup_deadline.get_or_init(|| {
                let end = self.started + Duration::from_millis(total_ms - reserved_ms);
                #[cfg(not(target_arch = "wasm32"))]
                if let Some(signal) = &self.deadline_signal {
                    let _ = signal.send(end);
                }
                end
            });
        }
    }

    pub(crate) fn expired(&self) -> bool {
        #[cfg(target_arch = "wasm32")]
        self.read_clock();
        self.stopped.load(Ordering::Relaxed) != 0
    }
    fn read_clock(&self) {
        if self
            .cleanup_deadline
            .get()
            .or(self.deadline.as_ref())
            .is_some_and(|end| Instant::now() >= *end)
        {
            self.stopped
                .compare_exchange(0, 2, Ordering::Relaxed, Ordering::Relaxed)
                .ok();
        }
    }
    pub(crate) fn test_expire_time_budget(&self) {
        self.stopped.store(2, Ordering::Relaxed);
    }

    pub(crate) fn state_checkpoint(&self) -> u64 {
        self.states.load(Ordering::Relaxed)
    }

    pub(crate) fn restore_state_checkpoint(&self, states: u64) {
        self.states.store(states, Ordering::Relaxed);
        self.stopped
            .compare_exchange(1, 0, Ordering::Relaxed, Ordering::Relaxed)
            .ok();
    }

    pub(crate) fn state_cap(&self) -> Option<u64> {
        self.max_states
    }

    pub(crate) fn take_state(&self) -> bool {
        if self.expired() {
            return false;
        }
        let taken = if let Some(max) = self.max_states {
            self.states
                .try_update(Ordering::Relaxed, Ordering::Relaxed, |states| {
                    (states < max).then(|| states + 1)
                })
                .is_ok()
        } else {
            self.states.fetch_add(1, Ordering::Relaxed);
            true
        };
        if !taken {
            self.stopped
                .compare_exchange(0, 1, Ordering::Relaxed, Ordering::Relaxed)
                .ok();
        }
        taken
    }

    pub(crate) fn exclude_constraint_states(&self, count: usize) {
        self.constraint_stopped
            .fetch_add(count as u64, Ordering::Relaxed);
    }
    pub(crate) fn add_transitions(&self, count: usize) {
        self.transitions.fetch_add(count as u64, Ordering::Relaxed);
    }
    pub(crate) fn details(&self) -> Option<Incomplete> {
        self.read_clock();
        let budget = match self.stopped.load(Ordering::Relaxed) {
            1 => "max_states",
            2 => "max_millis",
            _ => return None,
        };
        Some(Incomplete {
            budget,
            states: self
                .states
                .load(Ordering::Relaxed)
                .saturating_sub(self.constraint_stopped.load(Ordering::Relaxed)),
            transitions: self.transitions.load(Ordering::Relaxed),
            elapsed_ms: self.started.elapsed().as_millis() as u64,
        })
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn deadline_signal(
    mut end: Instant,
    stopped: Arc<AtomicU8>,
) -> Result<mpsc::Sender<Instant>, String> {
    let (signal, updates) = mpsc::channel();
    std::thread::Builder::new()
        .name("talia-budget".into())
        .spawn(move || {
            loop {
                match updates.recv_timeout(end.saturating_duration_since(Instant::now())) {
                    Ok(earlier) => end = earlier,
                    Err(mpsc::RecvTimeoutError::Timeout) => {
                        stopped
                            .compare_exchange(0, 2, Ordering::Relaxed, Ordering::Relaxed)
                            .ok();
                        break;
                    }
                    Err(mpsc::RecvTimeoutError::Disconnected) => break,
                }
            }
        })
        .map_err(|error| format!("cannot start budget deadline thread: {error}"))?;
    Ok(signal)
}

#[cfg(not(target_arch = "wasm32"))]
#[derive(Debug)]
pub(crate) struct DeadlineFlag {
    reached: Arc<std::sync::atomic::AtomicBool>,
    _cancel: mpsc::Sender<()>,
}
#[cfg(target_arch = "wasm32")]
#[derive(Debug)]
pub(crate) struct DeadlineFlag;

impl DeadlineFlag {
    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) fn new(end: Instant) -> Option<Self> {
        let reached = Arc::new(std::sync::atomic::AtomicBool::new(Instant::now() >= end));
        let (cancel, cancelled) = mpsc::channel::<()>();
        let flag = Arc::clone(&reached);
        std::thread::Builder::new()
            .name("talia-deadline".into())
            .spawn(move || {
                loop {
                    match cancelled.recv_timeout(end.saturating_duration_since(Instant::now())) {
                        Err(mpsc::RecvTimeoutError::Timeout) if Instant::now() >= end => {
                            flag.store(true, Ordering::Relaxed);
                            break;
                        }
                        Ok(()) | Err(mpsc::RecvTimeoutError::Timeout) => {}
                        Err(mpsc::RecvTimeoutError::Disconnected) => break,
                    }
                }
            })
            .ok()?;
        Some(Self {
            reached,
            _cancel: cancel,
        })
    }
    #[cfg(target_arch = "wasm32")]
    pub(crate) fn new(_end: Instant) -> Option<Self> {
        None
    }
    pub(crate) fn reached(&self) -> bool {
        #[cfg(not(target_arch = "wasm32"))]
        return self.reached.load(Ordering::Relaxed);
        #[cfg(target_arch = "wasm32")]
        false
    }
}

pub const GRAPH_JSON_LIMIT: usize = 3_000_000;

#[derive(Clone, Debug, Default, Serialize)]
pub struct Graph {
    pub variables: Vec<String>,
    pub paths: Vec<Path>,
    pub values: Vec<Vec<crate::trace::Value>>,
    pub states: Vec<Vec<Option<u32>>>,
    pub initial: Vec<usize>,
    pub actions: Vec<Action>,
    #[serde(serialize_with = "flat_edges")]
    pub edges: Vec<[usize; 3]>,
    #[serde(skip)]
    pub traces: Vec<GraphTrace>,
}

#[derive(Clone, Debug)]
pub struct GraphTrace {
    pub property: String,
    pub scenario: String,
    pub states: Vec<Option<usize>>,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Path {
    pub variable: usize,
    pub steps: Vec<Step>,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(untagged)]
pub enum Step {
    Key { key: crate::trace::Value },
    Field { record: String, field: String },
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Action {
    pub action: String,
    pub line: usize,
}

pub(crate) fn json_len<T: Serialize + ?Sized>(value: &T) -> usize {
    struct Count(usize);
    impl std::io::Write for Count {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            self.0 += bytes.len();
            Ok(bytes.len())
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    let mut count = Count(0);
    serde_json::to_writer(&mut count, value).expect("report values are JSON serializable");
    count.0
}

fn flat_edges<S: serde::Serializer>(
    edges: &[[usize; 3]],
    serializer: S,
) -> Result<S::Ok, S::Error> {
    use serde::ser::SerializeSeq;
    let mut sequence = serializer.serialize_seq(Some(edges.len() * 3))?;
    for number in edges.iter().flatten() {
        sequence.serialize_element(number)?;
    }
    sequence.end()
}

impl Graph {
    pub fn json_bytes(&self) -> usize {
        json_len(self)
    }
}
