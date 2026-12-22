use crate::clock::Instant;
use std::cell::RefCell;
use std::sync::{Arc, Mutex};

pub mod account;
mod engine_log;
pub mod phase_trace;
#[cfg(feature = "phase-trace")]
pub use engine_log::engine_now_ns;
pub use engine_log::{
    ENGINE_LOG_SCHEMA, begin_engine_log, end_engine_log, engine_counters_on, engine_event,
    engine_log_on, ms, ms_of,
};

pub const PROFILE_SCHEMA: &str = "talia-profile-v1";

thread_local! {
    static SESSION: RefCell<Option<Session>> = const { RefCell::new(None) };
}

#[derive(Clone)]
pub struct Session(Arc<Mutex<State>>);

#[derive(Default)]
struct State {
    profile: bool,
    rewrites: bool,
    phases: Vec<Phase>,
    stack: Vec<String>,
    opened: Vec<Instant>,
    logs: Vec<String>,
}

static LAST_RESORT: Mutex<Option<(Session, std::path::PathBuf, String)>> = Mutex::new(None);

pub fn keep_profile_for_last_resort(session: &Session, path: &std::path::Path, command: &str) {
    *LAST_RESORT
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner()) =
        Some((session.clone(), path.to_path_buf(), command.to_string()));
}

pub fn forget_profile_for_last_resort() {
    LAST_RESORT
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
        .take();
}

pub fn write_profile_at_last_resort(reason: &str) {
    let Ok(mut kept) = LAST_RESORT.try_lock() else {
        eprintln!("profile: not written: another thread held it at the last resort");
        return;
    };
    let Some((session, path, command)) = kept.take() else {
        return;
    };
    let Some(state) = session.lock_within(std::time::Duration::from_millis(250)) else {
        eprintln!(
            "profile: {} not written: another thread held the profile at the last resort",
            path.display()
        );
        return;
    };
    let phases = state.phases.clone();
    let open = Session::open_rows(&state);
    drop(state);
    let mut json = Session::json_of(&phases, &command);
    json["stopped"] = serde_json::json!(reason);
    json["open_phases"] = serde_json::json!(open);
    let written = serde_json::to_string_pretty(&json)
        .map_err(|error| error.to_string())
        .and_then(|text| std::fs::write(&path, text + "\n").map_err(|error| error.to_string()));
    if let Err(error) = written {
        eprintln!("profile: cannot write {}: {error}", path.display());
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Phase {
    pub path: String,
    pub calls: u64,
    pub wall_ns: u128,
    pub allocated_bytes: Option<u64>,
    pub counts: Vec<(&'static str, u64)>,
}

pub fn begin(profile: bool, rewrites: bool) -> Session {
    let session = Session(Arc::new(Mutex::new(State {
        profile,
        rewrites,
        ..State::default()
    })));
    SESSION.with(|slot| *slot.borrow_mut() = Some(session.clone()));
    session
}

pub fn end() {
    SESSION.with(|slot| *slot.borrow_mut() = None);
}

pub fn current() -> Option<Session> {
    SESSION.with(|slot| slot.borrow().clone())
}

pub fn enter(session: Option<Session>) -> Entered {
    let previous = SESSION.with(|slot| std::mem::replace(&mut *slot.borrow_mut(), session));
    Entered(previous)
}

pub struct Entered(Option<Session>);

impl Drop for Entered {
    fn drop(&mut self) {
        let previous = self.0.take();
        SESSION.with(|slot| *slot.borrow_mut() = previous);
    }
}

pub fn rewrites_on() -> bool {
    SESSION.with(|slot| {
        slot.borrow()
            .as_ref()
            .is_some_and(|session| session.lock().rewrites)
    })
}

pub fn keep_log(lines: String) {
    if let Some(session) = current() {
        let mut state = session.lock();
        if state.rewrites {
            state.logs.push(lines);
        }
    }
}

pub fn span(name: &'static str) -> Option<Span> {
    let session = SESSION.with(|slot| slot.borrow().clone())?;
    let path = {
        let mut state = session.lock();
        if !state.profile {
            return None;
        }
        let path = match state.stack.last() {
            Some(parent) => format!("{parent}/{name}"),
            None => name.to_string(),
        };
        state.stack.push(path.clone());
        state.opened.push(Instant::now());
        if !state.phases.iter().any(|phase| phase.path == path) {
            state.phases.push(Phase {
                path: path.clone(),
                calls: 0,
                wall_ns: 0,
                allocated_bytes: allocated().map(|_| 0),
                counts: vec![],
            });
        }
        path
    };
    Some(Span {
        session,
        path,
        counts: vec![],
        allocated: allocated(),
        started: Instant::now(),
    })
}

pub struct Span {
    session: Session,
    path: String,
    counts: Vec<(&'static str, u64)>,
    allocated: Option<u64>,
    started: Instant,
}

impl Span {
    pub fn count(&mut self, key: &'static str, value: u64) {
        match self.counts.iter_mut().find(|(name, _)| *name == key) {
            Some((_, total)) => *total += value,
            None => self.counts.push((key, value)),
        }
    }
}

impl Drop for Span {
    fn drop(&mut self) {
        let wall_ns = self.started.elapsed().as_nanos();
        let bytes = allocated()
            .zip(self.allocated)
            .map(|(now, then)| now.saturating_sub(then));
        let mut state = self.session.lock();
        if let Some(at) = state.stack.iter().rposition(|path| *path == self.path) {
            state.stack.remove(at);
            if at < state.opened.len() {
                state.opened.remove(at);
            }
        }
        let counts = std::mem::take(&mut self.counts);
        match state
            .phases
            .iter_mut()
            .find(|phase| phase.path == self.path)
        {
            Some(phase) => {
                phase.calls += 1;
                phase.wall_ns += wall_ns;
                phase.allocated_bytes = phase.allocated_bytes.zip(bytes).map(|(a, b)| a + b);
                for (key, value) in counts {
                    match phase.counts.iter_mut().find(|(name, _)| *name == key) {
                        Some((_, total)) => *total += value,
                        None => phase.counts.push((key, value)),
                    }
                }
            }
            None => state.phases.push(Phase {
                path: std::mem::take(&mut self.path),
                calls: 1,
                wall_ns,
                allocated_bytes: bytes,
                counts,
            }),
        }
    }
}

fn allocated() -> Option<u64> {
    #[cfg(all(feature = "counters", feature = "native"))]
    {
        Some(
            crate::explore::counters::slots::alloc_bytes.load(std::sync::atomic::Ordering::Relaxed),
        )
    }
    #[cfg(not(all(feature = "counters", feature = "native")))]
    {
        None
    }
}

impl Session {
    fn lock(&self) -> std::sync::MutexGuard<'_, State> {
        self.0
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    pub fn logs(&self) -> Vec<String> {
        self.lock().logs.clone()
    }

    pub fn phases(&self) -> Vec<Phase> {
        self.lock().phases.clone()
    }

    fn lock_within(&self, wait: std::time::Duration) -> Option<std::sync::MutexGuard<'_, State>> {
        let started = Instant::now();
        loop {
            match self.0.try_lock() {
                Ok(state) => return Some(state),
                Err(std::sync::TryLockError::Poisoned(poisoned)) => {
                    return Some(poisoned.into_inner());
                }
                Err(std::sync::TryLockError::WouldBlock) if started.elapsed() < wait => {
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
                Err(std::sync::TryLockError::WouldBlock) => return None,
            }
        }
    }

    fn open_rows(state: &State) -> Vec<serde_json::Value> {
        state
            .stack
            .iter()
            .zip(&state.opened)
            .map(|(path, opened)| {
                serde_json::json!({
                    "phase": path,
                    "open_ns": opened.elapsed().as_nanos() as u64,
                })
            })
            .collect()
    }

    pub fn self_ns(phases: &[Phase], phase: &Phase) -> u128 {
        let prefix = format!("{}/", phase.path);
        let below: u128 = phases
            .iter()
            .filter(|other| {
                other
                    .path
                    .strip_prefix(&prefix)
                    .is_some_and(|rest| !rest.contains('/'))
            })
            .map(|other| other.wall_ns)
            .sum();
        phase.wall_ns.saturating_sub(below)
    }

    pub fn top(&self) -> Option<(String, u128, u128)> {
        Self::top_of(&self.phases())
    }

    fn top_of(phases: &[Phase]) -> Option<(String, u128, u128)> {
        let total = phases
            .iter()
            .filter(|phase| !phase.path.contains('/'))
            .map(|phase| phase.wall_ns)
            .sum();
        phases
            .iter()
            .map(|phase| (phase.path.clone(), Self::self_ns(phases, phase)))
            .max_by_key(|(_, own)| *own)
            .map(|(path, own)| (path, own, total))
    }

    pub fn profile_json(&self, command: &str) -> serde_json::Value {
        Self::json_of(&self.phases(), command)
    }

    fn json_of(phases: &[Phase], command: &str) -> serde_json::Value {
        let rows = phases
            .iter()
            .map(|phase| {
                let counts = phase
                    .counts
                    .iter()
                    .map(|(key, value)| ((*key).to_string(), serde_json::json!(value)))
                    .collect::<serde_json::Map<_, _>>();
                serde_json::json!({
                    "phase": phase.path,
                    "calls": phase.calls,
                    "wall_ns": phase.wall_ns as u64,
                    "self_ns": Self::self_ns(phases, phase) as u64,
                    "allocated_bytes": phase.allocated_bytes,
                    "counts": counts,
                })
            })
            .collect::<Vec<_>>();
        let top = Self::top_of(phases)
            .map(|(phase, own, _)| serde_json::json!({ "phase": phase, "self_ns": own as u64 }));
        serde_json::json!({
            "schema": PROFILE_SCHEMA,
            "command": command,
            "allocated_bytes": if allocated().is_some() {
                "counting allocator of the counters build"
            } else {
                "not counted: build with --features counters"
            },
            "phases": rows,
            "top": top,
        })
    }
}

#[macro_export]
macro_rules! ledger_scope {
    ($tag:ident) => {
        #[cfg(feature = "counters")]
        let _ledger_scope = $crate::explore::ledger::Scope::new($crate::explore::ledger::Tag::$tag);
    };
}
