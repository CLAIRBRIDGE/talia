use super::super::*;
#[path = "action_cache/analysis.rs"]
mod analysis;
use analysis::Analysis;

const WRITE_LIMIT: usize = 4096;
const GUARD_LIMIT: usize = 1024;
const MAX_INPUTS: usize = 6;
const MAX_PATH_VALUES: usize = 4;

#[derive(Default)]
struct Reads {
    states: BTreeSet<usize>,
    bindings: BTreeSet<usize>,
}

#[derive(Clone, Copy)]
struct Inputs<'a> {
    hash: u64,
    site: usize,
    count: usize,
    values: [Option<Value<'a>>; MAX_INPUTS],
}
impl Inputs<'_> {
    fn matches(&self, other: &Self) -> bool {
        self.site == other.site
            && self.values[..self.count]
                .iter()
                .zip(&other.values)
                .all(|(a, b)| match (a, b) {
                    (None, None) => true,
                    (Some(a), Some(b)) => a.cache_identity() == b.cache_identity(),
                    _ => false,
                })
    }
}

struct Entry<'a, T> {
    inputs: Inputs<'a>,
    result: T,
}

struct Table<'a, T, const N: usize>(Box<[Option<Entry<'a, T>>]>);
impl<T, const N: usize> Default for Table<'_, T, N> {
    fn default() -> Self {
        Self((0..N).map(|_| None).collect())
    }
}
impl<'a, T, const N: usize> Table<'a, T, N> {
    fn get(&self, inputs: &Inputs<'a>) -> Option<&T> {
        let entry = self.0.get(inputs.hash as usize & (N - 1))?.as_ref()?;
        (entry.inputs.hash == inputs.hash && entry.inputs.matches(inputs)).then_some(&entry.result)
    }
    fn insert(&mut self, inputs: Inputs<'a>, result: T) {
        self.0[inputs.hash as usize & (N - 1)] = Some(Entry { inputs, result });
    }
}

#[derive(Clone, Copy)]
pub(crate) struct CachedWritten<'a> {
    pub(crate) value: Value<'a>,
    keys: [Value<'a>; MAX_PATH_VALUES],
    ends: [u8; MAX_PATH_VALUES],
    paths: usize,
}
impl<'a> CachedWritten<'a> {
    fn new(value: Value<'a>, paths: &[Vec<Value<'a>>]) -> Option<Self> {
        if paths.len() > MAX_PATH_VALUES
            || paths.iter().map(Vec::len).sum::<usize>() > MAX_PATH_VALUES
        {
            return None;
        }
        let mut cached = Self {
            value,
            keys: [Value::Bool(false); MAX_PATH_VALUES],
            ends: [0; MAX_PATH_VALUES],
            paths: paths.len(),
        };
        let mut end = 0;
        for (index, path) in paths.iter().enumerate() {
            cached.keys[end..end + path.len()].copy_from_slice(path);
            end += path.len();
            cached.ends[index] = end as u8;
        }
        Some(cached)
    }
    pub(crate) fn paths(&self) -> impl Iterator<Item = &[Value<'a>]> {
        let mut start = 0;
        self.ends[..self.paths].iter().map(move |end| {
            let path = &self.keys[start..*end as usize];
            start = *end as usize;
            path
        })
    }
}

type Totals = Arc<[AtomicU64; 4]>;
#[derive(Default)]
struct Worker<'a> {
    guards: Table<'a, bool, GUARD_LIMIT>,
    writes: Table<'a, CachedWritten<'a>, WRITE_LIMIT>,
    counts: [u64; 4],
    totals: Option<Totals>,
}
impl Drop for Worker<'_> {
    fn drop(&mut self) {
        if let Some(totals) = &self.totals {
            for (total, count) in totals.iter().zip(self.counts) {
                total.fetch_add(count, Ordering::Relaxed);
            }
        }
    }
}

pub(crate) struct Caches<'a> {
    statistics: bool,
    writes: HashMap<usize, Reads>,
    guards: Vec<Option<Reads>>,
    workers: eval_cache::WorkerCaches<Worker<'a>>,
    totals: Totals,
}

impl<'a> Caches<'a> {
    pub(crate) fn new(model: &core::Model, statistics: bool) -> Self {
        let mut analysis = Analysis {
            model,
            definitions: vec![None; model.symbols.len()],
            states: vec![None; model.symbols.len()],
        };
        for definition in &model.definitions {
            analysis.definitions[definition.symbol.0] = Some(&definition.kind);
        }
        for (slot, symbol) in model.states.iter().enumerate() {
            analysis.states[symbol.0] = Some(slot);
        }
        let mut writes = HashMap::default();
        let mut guards: Vec<Option<Reads>> = (0..model.expressions.len()).map(|_| None).collect();
        for action in &model.actions {
            if let ActionKind::Guard { condition, .. } = action.kind {
                guards[condition.0] = analysis.guard(condition).filter(Self::small);
            }
            if let ActionKind::Updates(updates) = &action.kind
                && updates.phase == Phase::Next
            {
                for write in &updates.writes {
                    if let Some(reads) = analysis.write(write).filter(Self::small) {
                        writes.insert(write as *const Write as usize, reads);
                    }
                }
            }
        }
        Self {
            statistics,
            writes,
            guards,
            workers: eval_cache::WorkerCaches::default(),
            totals: Arc::new(std::array::from_fn(|_| AtomicU64::new(0))),
        }
    }

    pub(crate) fn disable(&mut self) {
        self.writes.clear();
    }

    pub(crate) fn disable_guards(&mut self) {
        self.guards.iter_mut().for_each(|reads| *reads = None);
    }

    pub(crate) fn with_worker<R>(&self, f: impl FnOnce() -> R) -> R {
        self.workers.scope(f)
    }

    pub(crate) fn parked_bytes(&self) -> usize {
        self.workers
            .parked_bytes(|worker| {
                std::mem::size_of_val(&*worker.guards.0)
                    .saturating_add(std::mem::size_of_val(&*worker.writes.0))
            })
            .saturating_add(memory::arc_bytes(&self.totals))
    }

    fn small(reads: &Reads) -> bool {
        reads.states.len() + reads.bindings.len() <= MAX_INPUTS
    }

    pub(crate) fn clear(&self) {
        self.workers.clear();
    }

    fn inputs(
        reads: &Reads,
        site: usize,
        state: &State<'a>,
        environment: &Environment<'a>,
    ) -> Inputs<'a> {
        #[cfg(feature = "native")]
        let mut hasher = rustc_hash::FxHasher::default();
        #[cfg(not(feature = "native"))]
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        site.hash(&mut hasher);
        let mut values = [None; MAX_INPUTS];
        for (out, value) in values.iter_mut().zip(
            reads
                .states
                .iter()
                .map(|slot| Some(state.0[*slot]))
                .chain(reads.bindings.iter().map(|symbol| environment[*symbol])),
        ) {
            *out = value;
            match value {
                Some(value) => {
                    true.hash(&mut hasher);
                    value.cache_identity().hash(&mut hasher);
                }
                None => false.hash(&mut hasher),
            }
        }
        Inputs {
            hash: hasher.finish(),
            site,
            count: reads.states.len() + reads.bindings.len(),
            values,
        }
    }

    fn count(&self, worker: &mut Worker<'a>, index: usize) {
        if self.statistics {
            worker
                .totals
                .get_or_insert_with(|| Arc::clone(&self.totals));
            worker.counts[index] += 1;
        }
    }

    pub(crate) fn write(
        &self,
        write: &Write,
        state: Option<&State<'a>>,
        environment: &Environment<'a>,
    ) -> WriteLookup<'a> {
        let site = write as *const Write as usize;
        let (Some(reads), Some(state)) = (self.writes.get(&site), state) else {
            return WriteLookup::Uncached;
        };
        let inputs = Self::inputs(reads, site, state, environment);
        self.workers.with(|worker| {
            if let Some(result) = worker.writes.get(&inputs).copied() {
                self.count(worker, 2);
                WriteLookup::Hit(result)
            } else {
                self.count(worker, 3);
                WriteLookup::Miss(WriteInputs(inputs))
            }
        })
    }

    pub(crate) fn remember_write(
        &self,
        inputs: WriteInputs<'a>,
        value: Value<'a>,
        paths: &[Vec<Value<'a>>],
    ) {
        if let Some(result) = CachedWritten::new(value, paths) {
            self.workers
                .with(|worker| worker.writes.insert(inputs.0, result));
        }
    }

    pub(crate) fn guard(
        &self,
        condition: ExprId,
        state: &State<'a>,
        environment: &Environment<'a>,
    ) -> GuardLookup<'a> {
        let Some(reads) = &self.guards[condition.0] else {
            return GuardLookup::Uncached;
        };
        let inputs = Self::inputs(reads, condition.0, state, environment);
        self.workers.with(|worker| {
            if let Some(result) = worker.guards.get(&inputs).copied() {
                self.count(worker, 0);
                GuardLookup::Hit(result)
            } else {
                self.count(worker, 1);
                GuardLookup::Miss(GuardInputs(inputs))
            }
        })
    }

    pub(crate) fn remember_guard(&self, inputs: GuardInputs<'a>, result: bool) {
        self.workers
            .with(|worker| worker.guards.insert(inputs.0, result));
    }
}

impl Drop for Caches<'_> {
    fn drop(&mut self) {
        if self.statistics {
            self.clear();
            let counts: Vec<_> = self
                .totals
                .iter()
                .map(|v| v.load(Ordering::Relaxed))
                .collect();
            crate::observe::engine_event("action_cache", || {
                serde_json::json!({
                    "guard_hits": counts[0],
                    "guard_misses": counts[1],
                    "write_hits": counts[2],
                    "write_misses": counts[3],
                    "guard_sites": self.guards.iter().flatten().count(),
                    "write_sites": self.writes.len(),
                })
            });
        }
    }
}

pub(crate) struct WriteInputs<'a>(Inputs<'a>);

pub(crate) enum WriteLookup<'a> {
    Uncached,
    Hit(CachedWritten<'a>),
    Miss(WriteInputs<'a>),
}

pub(crate) struct GuardInputs<'a>(Inputs<'a>);
#[expect(
    clippy::large_enum_variant,
    reason = "Pass the guard-cache miss inputs to remember_guard without allocating a box"
)]
pub(crate) enum GuardLookup<'a> {
    Uncached,
    Hit(bool),
    Miss(GuardInputs<'a>),
}

#[cfg(test)]
mod parked_tests {
    use super::*;
    use std::cell::RefCell;
    use std::mem::size_of;

    #[test]
    fn returned_action_cache_boxes_and_fallback_keep_both_tables() {
        let caches = eval_cache::WorkerCaches::<Worker<'_>>::default();
        let tables = GUARD_LIMIT * size_of::<Option<Entry<'_, bool>>>()
            + WRITE_LIMIT * size_of::<Option<Entry<'_, CachedWritten<'_>>>>();
        let heap = |w: &Worker<'_>| {
            std::mem::size_of_val(&*w.guards.0) + std::mem::size_of_val(&*w.writes.0)
        };
        assert_eq!(caches.parked_bytes(heap), tables);

        let barrier = std::sync::Barrier::new(3);
        std::thread::scope(|scope| {
            for _ in 0..2 {
                scope.spawn(|| {
                    caches.scope(|| {
                        barrier.wait();
                    })
                });
            }
            barrier.wait();
        });
        let mut slots = Vec::new();
        for _ in 0..2 {
            slots.push(std::ptr::null::<RefCell<Worker<'_>>>());
        }
        let expected = 3 * tables
            + 2 * size_of::<RefCell<Worker<'_>>>()
            + slots.capacity() * size_of::<Box<RefCell<Worker<'_>>>>();
        assert_eq!(caches.parked_bytes(heap), expected);
        caches.clear();
        assert_eq!(caches.parked_bytes(heap), expected);
    }
}
