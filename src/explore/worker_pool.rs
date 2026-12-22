use super::*;
use crate::spec_trace::{spec_expand_begin, spec_step, spec_thread};
use std::sync::{Condvar, MutexGuard, PoisonError};
use std::thread::{Scope, ScopedJoinHandle};

type Expand<'r, 'a> = &'r (dyn Fn(&LevelWork<'a>) + Sync);

fn spawn_worker<'scope, 'env>(
    scope: &'scope Scope<'scope, 'env>,
    work: impl FnOnce() + Send + 'scope,
) -> Option<ScopedJoinHandle<'scope, ()>> {
    crate::trace::spawn_native(scope, "talia-native-worker", work)
}

pub(super) fn expand_in_new_threads<'a>(
    work: &LevelWork<'a>,
    count: usize,
    expand: Expand<'_, 'a>,
) {
    thread::scope(|scope| {
        let handles: Vec<_> = (0..count)
            .map_while(|_| spawn_worker(scope, move || expand(work)))
            .collect();
        if handles.is_empty() {
            expand(work);
        }
        let mut panicked = false;
        for handle in handles {
            panicked |= handle.join().is_err();
        }
        assert!(!panicked, "a native exploration worker panicked");
    });
}

pub(super) fn expand_with_pool<'a>(
    count: usize,
    seen: &Visited,
    expand: Expand<'_, 'a>,
    expand_levels: impl FnOnce(&mut dyn FnMut(LevelWork<'a>, usize) -> LevelWork<'a>),
) {
    let charge = seen.pool_live_charge();
    let shared = PoolShared::new(count);
    thread::scope(|scope| {
        let mut pool = WorkerPool::new(scope, &shared, expand);
        charge.set(pool.parked_bytes());
        expand_levels(&mut |work, count| {
            let (work, retained) = pool.run(work, count);
            charge.set(pool.parked_bytes().saturating_add(retained));
            work
        });
    });
}

struct PoolState<'a> {
    work: Option<Arc<LevelWork<'a>>>,
    generation: u64,
    wanted: usize,
    running: usize,
    worker_bytes: usize,
    closing: bool,
    panicked: bool,
}

struct PoolShared<'a> {
    state: Mutex<PoolState<'a>>,
    start: Vec<Condvar>,
    done: Condvar,
}

impl<'a> PoolShared<'a> {
    fn new(workers: usize) -> Self {
        Self {
            state: Mutex::new(PoolState {
                work: None,
                generation: 0,
                wanted: 0,
                running: 0,
                worker_bytes: 0,
                closing: false,
                panicked: false,
            }),
            start: (0..workers).map(|_| Condvar::new()).collect(),
            done: Condvar::new(),
        }
    }

    fn lock(&self) -> MutexGuard<'_, PoolState<'a>> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn worker(&self, index: usize, expand: Expand<'_, 'a>) {
        spec_thread!(index);
        crate::observe::phase_trace::set_worker(index);
        let mut seen = 0;
        let mut retained = 0;
        loop {
            crate::phase_span!(let park = W_PARK);
            let mut state = self.lock();
            let claimed = loop {
                spec_step!(
                    "worker_lock_and_check",
                    closing = state.closing,
                    generation = state.generation,
                    seen = seen,
                    wanted = state.wanted,
                );
                if state.closing {
                    spec_step!("worker_exit_release");
                    return;
                }
                if state.generation != seen && index < state.wanted {
                    seen = state.generation;
                    break Arc::clone(state.work.as_ref().expect("a started level has work"));
                }
                state = self.start[index]
                    .wait(state)
                    .unwrap_or_else(PoisonError::into_inner);
            };
            crate::phase_span_end!(park);
            spec_step!("worker_claim_release", seen = seen);
            spec_expand_begin!();
            drop(state);
            let _finish = Finish(self, &mut retained);
            let work = claimed;
            expand(&work);
        }
    }
}

struct Finish<'r, 'a>(&'r PoolShared<'a>, &'r mut usize);
impl Drop for Finish<'_, '_> {
    fn drop(&mut self) {
        spec_step!("worker_drop_level", unwinding = thread::panicking());
        let mut state = self.0.lock();
        if !thread::panicking() {
            let current = memory::parked_thread_bytes();
            if state.worker_bytes != usize::MAX {
                state.worker_bytes = (state.worker_bytes - *self.1).saturating_add(current);
            }
            *self.1 = current;
        }
        state.running -= 1;
        state.panicked |= thread::panicking();
        spec_step!(
            "finish_lock_and_update",
            running = state.running,
            panicked = state.panicked,
        );
        if state.running == 0 {
            spec_step!("finish_notify");
            self.0.done.notify_one();
        }
        spec_step!("finish_release");
    }
}

struct WorkerPool<'scope, 'env, 'a> {
    scope: &'scope Scope<'scope, 'env>,
    shared: &'scope PoolShared<'a>,
    expand: Expand<'scope, 'a>,
    handles: Vec<ScopedJoinHandle<'scope, ()>>,
}

impl<'scope, 'env, 'a> WorkerPool<'scope, 'env, 'a> {
    fn new(
        scope: &'scope Scope<'scope, 'env>,
        shared: &'scope PoolShared<'a>,
        expand: Expand<'scope, 'a>,
    ) -> Self {
        Self {
            scope,
            shared,
            expand,
            handles: Vec::new(),
        }
    }

    fn parked_bytes(&self) -> usize {
        use std::mem::{size_of, size_of_val};

        size_of_val(self)
            .saturating_add(size_of_val(self.shared))
            .saturating_add(
                self.shared
                    .start
                    .capacity()
                    .saturating_mul(size_of::<Condvar>()),
            )
            .saturating_add(
                self.handles
                    .capacity()
                    .saturating_mul(size_of::<ScopedJoinHandle<'_, ()>>()),
            )
    }

    fn run(&mut self, work: LevelWork<'a>, count: usize) -> (LevelWork<'a>, usize) {
        crate::phase_span!(RUN);
        let work = Arc::new(work);
        {
            let mut state = self.shared.lock();
            state.work = Some(Arc::clone(&work));
            state.generation += 1;
            state.wanted = count;
            state.running = count;
            spec_step!(
                "run_lock_and_publish",
                generation = state.generation,
                wanted = state.wanted,
                running = state.running,
                arc_refs = Arc::strong_count(&work),
            );
            spec_step!("run_release");
        }
        while self.handles.len() < count {
            let (index, shared, expand) = (self.handles.len(), self.shared, self.expand);
            spec_step!("run_spawn", spawned = index);
            let worker = move || shared.worker(index, expand);
            let Some(handle) = spawn_worker(self.scope, worker) else {
                let mut state = self.shared.lock();
                state.running -= count - self.handles.len();
                state.wanted = self.handles.len();
                drop(state);
                if self.handles.is_empty() {
                    (self.expand)(&work);
                }
                break;
            };
            self.handles.push(handle);
        }
        let count = count.min(self.handles.len());
        spec_step!("run_spawn", spawned = self.handles.len());
        for start in &self.shared.start[..count] {
            spec_step!("run_notify", exit = false);
            start.notify_one();
        }
        spec_step!("run_notify", exit = true);
        let mut state = self.shared.lock();
        while state.running > 0 {
            spec_step!("run_wait_lock_and_check", running = state.running);
            state = self
                .shared
                .done
                .wait(state)
                .unwrap_or_else(PoisonError::into_inner);
        }
        state.work = None;
        let panicked = state.panicked;
        let worker_bytes = state.worker_bytes;
        spec_step!(
            "run_wait_lock_and_check",
            running = state.running,
            panicked = panicked,
        );
        spec_step!("run_return_release");
        drop(state);
        spec_step!("run_assert_panic", panicked = panicked);
        assert!(!panicked, "a native exploration worker panicked");
        spec_step!("run_into_inner", arc_refs = Arc::strong_count(&work));
        (
            Arc::into_inner(work).expect("finished workers hold no level"),
            worker_bytes,
        )
    }
}

impl Drop for WorkerPool<'_, '_, '_> {
    fn drop(&mut self) {
        #[cfg(not(feature = "spec-trace"))]
        {
            self.shared.lock().closing = true;
        }
        #[cfg(feature = "spec-trace")]
        {
            let mut state = self.shared.lock();
            state.closing = true;
            spec_step!("drop_lock_and_close");
            spec_step!("drop_release");
        }
        for start in &self.shared.start {
            spec_step!("drop_notify", exit = false);
            start.notify_one();
        }
        spec_step!("drop_notify", exit = true);
        for handle in self.handles.drain(..) {
            let _ = handle.join();
            spec_step!("drop_join", exit = false);
        }
        spec_step!("drop_join", exit = true);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn empty_level() -> LevelWork<'static> {
        LevelWork::new(Vec::new())
    }

    #[test]
    fn workers_stay_across_levels_and_small_levels_wake_fewer() {
        let threads = Mutex::new(HashSet::default());
        let expand = |_: &LevelWork<'static>| {
            threads.lock_any().insert(thread::current().id());
        };
        let shared = PoolShared::new(4);
        thread::scope(|scope| {
            let mut pool = WorkerPool::new(scope, &shared, &expand);
            let mut work = empty_level();
            for level in 0..200 {
                (work, _) = pool.run(work, if level % 2 == 0 { 2 } else { 3 });
            }
        });
        assert_eq!(threads.lock_any().len(), 3);
    }

    #[test]
    fn pool_charges_live_storage_and_symmetry_across_mixed_widths() {
        use std::mem::{MaybeUninit, size_of};

        let group = SymmetryGroup::from_sets(&[symmetry::SetSpec {
            owner: SymbolId(0),
            variants: 2,
            members: vec![0, 1],
        }]);
        let length = AtomicUsize::new(256);
        let measured = Mutex::new(HashMap::default());
        let seen = Visited::new(8, true);
        let base = seen.estimated_bytes();
        let expand = |_: &LevelWork<'static>| {
            let state = State(vec![Value::Int(1); length.load(Ordering::Relaxed)]);
            let key = group.canonical(&state);
            let mut env = Environment::new(length.load(Ordering::Relaxed));
            env.bind(0, Some(Value::Int(2)));
            drop(env);
            let retained = memory::parked_thread_bytes();
            assert!(retained > symmetry::parked_work_bytes());
            assert!(retained >= key.as_bytes().len());
            measured
                .lock()
                .unwrap()
                .insert(thread::current().id(), retained);
        };
        let configured = 8;
        let pool_objects = size_of::<PoolShared<'_>>() + size_of::<WorkerPool<'_, '_, '_>>();
        let condvar_slots = configured * size_of::<Condvar>();
        let mut handle_slots: Vec<MaybeUninit<ScopedJoinHandle<'_, ()>>> = Vec::new();
        expand_with_pool(configured, &seen, &expand, |run| {
            assert_eq!(seen.estimated_bytes() - base, pool_objects + condvar_slots);
            for (count, fields, live) in [(2, 256, 2), (5, 2048, 5), (1, 8, 5)] {
                length.store(fields, Ordering::Relaxed);
                let _ = run(empty_level(), count);
                let owners = measured.lock_any();
                assert_eq!(owners.len(), live);
                let workspaces = owners.values().sum::<usize>();
                while handle_slots.len() < live {
                    handle_slots.push(MaybeUninit::uninit());
                }
                assert!(handle_slots.capacity() > handle_slots.len());
                let handles = handle_slots.capacity() * size_of::<ScopedJoinHandle<'_, ()>>();
                assert_eq!(
                    seen.estimated_bytes() - base,
                    pool_objects + condvar_slots + handles + workspaces
                );
            }
        });
        assert_eq!(seen.estimated_bytes(), base);

        expand_in_new_threads(&empty_level(), 2, &expand);
        assert_eq!(seen.estimated_bytes(), base);
    }

    #[test]
    fn a_worker_panic_reaches_the_caller_and_the_scope_ends() {
        let expand = |_: &LevelWork<'static>| panic!("worker panic");
        let shared = PoolShared::new(2);
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            thread::scope(|scope| {
                let mut pool = WorkerPool::new(scope, &shared, &expand);
                let _ = pool.run(empty_level(), 2);
            });
        }));
        assert!(result.is_err());
    }

    #[test]
    fn expand_in_new_threads_reports_a_panic() {
        let expand = |_: &LevelWork<'static>| panic!("worker panic");
        let work = empty_level();
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            expand_in_new_threads(&work, 2, &expand);
        }));
        assert!(result.is_err());
    }
}
