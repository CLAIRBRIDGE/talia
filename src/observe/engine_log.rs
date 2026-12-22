use crate::clock::Instant;
use serde_json::{Map, Value, json};
use std::fs::File;
use std::io::{LineWriter, Write};
use std::path::Path;
#[cfg(feature = "phase-trace")]
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Mutex, MutexGuard, TryLockError};
use std::time::Duration;

pub const ENGINE_LOG_SCHEMA: &str = "talia-engine-log-v1";

static ON: AtomicBool = AtomicBool::new(false);
static COUNTERS: AtomicBool = AtomicBool::new(false);
static SINK: Mutex<Option<Sink>> = Mutex::new(None);
#[cfg(feature = "phase-trace")]
static EPOCH: OnceLock<Instant> = OnceLock::new();

#[cfg(feature = "phase-trace")]
pub fn engine_now_ns() -> u64 {
    EPOCH
        .get()
        .map_or(0, |epoch| epoch.elapsed().as_nanos() as u64)
}

struct Sink {
    file: LineWriter<File>,
    started: Instant,
    events: u64,
    error: Option<String>,
    path: String,
}

impl Sink {
    fn write(&mut self, line: &Value) {
        if self.error.is_some() {
            return;
        }
        if let Err(error) = writeln!(self.file, "{line}") {
            self.error = Some(format!("cannot write {}: {error}", self.path));
        }
    }

    fn event(&mut self, event: &'static str, fields: Value) {
        let mut line = Map::new();
        line.insert("event".into(), event.into());
        line.insert("t_ms".into(), json!(ms(self.started.elapsed())));
        if let Value::Object(fields) = fields {
            line.extend(fields);
        }
        self.events += 1;
        self.write(&Value::Object(line));
    }

    fn close(mut self) -> Result<(), String> {
        let line = json!({
            "event": "end",
            "t_ms": ms(self.started.elapsed()),
            "events": self.events,
        });
        self.write(&line);
        if self.error.is_none()
            && let Err(error) = self.file.flush()
        {
            self.error = Some(format!("cannot write {}: {error}", self.path));
        }
        self.error.map_or(Ok(()), Err)
    }
}

fn slot() -> std::sync::MutexGuard<'static, Option<Sink>> {
    SINK.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

pub(crate) fn lock_within<T>(mutex: &Mutex<T>, wait: Duration) -> Option<MutexGuard<'_, T>> {
    let started = Instant::now();
    loop {
        match mutex.try_lock() {
            Ok(guard) => return Some(guard),
            Err(TryLockError::Poisoned(poisoned)) => return Some(poisoned.into_inner()),
            Err(TryLockError::WouldBlock) if started.elapsed() < wait => {
                std::thread::sleep(Duration::from_millis(5));
            }
            Err(TryLockError::WouldBlock) => return None,
        }
    }
}

#[inline]
pub fn engine_log_on() -> bool {
    ON.load(Ordering::Relaxed)
}

#[inline]
pub fn engine_counters_on() -> bool {
    COUNTERS.load(Ordering::Relaxed)
}

pub fn begin_engine_log(path: &Path, command: &str, counters: bool) -> Result<(), String> {
    let file =
        File::create(path).map_err(|error| format!("cannot write {}: {error}", path.display()))?;
    let started = Instant::now();
    #[cfg(feature = "phase-trace")]
    let _ = EPOCH.set(started);
    let mut sink = Sink {
        file: LineWriter::new(file),
        started,
        events: 0,
        error: None,
        path: path.display().to_string(),
    };
    sink.write(&json!({
        "schema": ENGINE_LOG_SCHEMA,
        "event": "start",
        "t_ms": 0.0,
        "command": command,
        "talia": env!("CARGO_PKG_VERSION"),
        "pid": std::process::id(),
        "counters": counters,
    }));
    *slot() = Some(sink);
    COUNTERS.store(counters, Ordering::Relaxed);
    ON.store(true, Ordering::Relaxed);
    Ok(())
}

pub fn engine_event(event: &'static str, fields: impl FnOnce() -> Value) {
    if !engine_log_on() {
        return;
    }
    let fields = fields();
    if let Some(sink) = slot().as_mut() {
        sink.event(event, fields);
    }
}

pub fn end_engine_log() -> Result<(), String> {
    ON.store(false, Ordering::Relaxed);
    COUNTERS.store(false, Ordering::Relaxed);
    let Some(sink) = slot().take() else {
        return Ok(());
    };
    sink.close()
}

pub(crate) fn close_within(wait: Duration, events: Vec<(&'static str, Value)>) {
    ON.store(false, Ordering::Relaxed);
    COUNTERS.store(false, Ordering::Relaxed);
    let Some(mut held) = lock_within(&SINK, wait) else {
        return;
    };
    let Some(mut sink) = held.take() else {
        return;
    };
    for (event, fields) in events {
        sink.event(event, fields);
    }
    let _ = sink.close();
}

pub fn ms(duration: Duration) -> f64 {
    ms_of(duration.as_secs_f64() * 1000.0)
}

pub fn ms_of(milliseconds: f64) -> f64 {
    (milliseconds * 1000.0).round() / 1000.0
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::{Arc, mpsc};

    #[test]
    fn a_held_lock_is_given_up_after_its_wait_and_a_poisoned_lock_is_taken() {
        let mutex = Arc::new(Mutex::new(0));
        let (held, is_held) = mpsc::channel();
        let (release, released) = mpsc::channel::<()>();
        let holder = {
            let mutex = Arc::clone(&mutex);
            std::thread::spawn(move || {
                let _guard = mutex.lock().unwrap();
                held.send(()).unwrap();
                let _ = released.recv();
            })
        };
        is_held.recv().unwrap();
        let started = Instant::now();
        assert!(lock_within(&mutex, Duration::from_millis(50)).is_none());
        let waited = started.elapsed();
        assert!(
            waited >= Duration::from_millis(50) && waited < Duration::from_secs(5),
            "{waited:?}"
        );
        release.send(()).unwrap();
        holder.join().unwrap();
        assert!(lock_within(&mutex, Duration::ZERO).is_some());
        let poisoner = {
            let mutex = Arc::clone(&mutex);
            std::thread::spawn(move || {
                let _guard = mutex.lock().unwrap();
                panic!("this test poisons the lock");
            })
        };
        assert!(poisoner.join().is_err());
        assert!(mutex.is_poisoned());
        assert!(lock_within(&mutex, Duration::ZERO).is_some());
    }
}
