use super::*;
use crate::explore::worker_panic::LockAny;
use crate::spec_trace::{spec_state, spec_step};

pub(super) struct Successor<'a> {
    pub transition: Transition<'a>,
    pub action_stopped: bool,
    pub stopped: bool,
    pub encoded: EncodedState,
    pub key: EncodedState,
    pub claim: Arc<visited::SeenEntry>,
    pub held: bool,
}

#[cfg(test)]
pub(super) fn prepare<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    spec: &str,
    transition: Transition<'a>,
    action_stopped: bool,
    seen: &Visited,
    symmetry: Option<&SymmetryGroup>,
) -> Result<Successor<'a>, RuntimeError> {
    prepare_until(
        explorer,
        scenario,
        spec,
        transition,
        action_stopped,
        seen,
        symmetry,
        &|| false,
    )
    .map(Option::unwrap)
}

pub(super) fn prepare_until<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    spec: &str,
    transition: Transition<'a>,
    action_stopped: bool,
    seen: &Visited,
    symmetry: Option<&SymmetryGroup>,
    stop: &dyn Fn() -> bool,
) -> Result<Option<Successor<'a>>, RuntimeError> {
    let encoded = EncodedState::encode(&transition.successor);
    spec_state!(fingerprint(encoded.as_bytes()).0, encoded.as_bytes());
    spec_step!(
        "worker_search_expand",
        exit = false,
        target = fingerprint(encoded.as_bytes()).0,
    );
    let (constraints, actions, view) = explorer.spec_clauses(spec);
    if constraints.is_empty() && actions.is_empty() && view.is_none() && symmetry.is_none() {
        let Some((claim, _, held)) = seen
            .claim_with_fingerprint_until(&encoded, stop)
            .map_err(|error| engine_error(explorer, error))?
        else {
            return Ok(None);
        };
        spec_step!("worker_search_expand_next");
        let encoded = if held { encoded.settled() } else { encoded };
        return Ok(Some(Successor {
            key: encoded.clone(),
            encoded,
            transition,
            action_stopped,
            stopped: action_stopped,
            claim,
            held,
        }));
    }
    let mut environment = explorer.scenario_environment(scenario)?;
    let classified = explorer.classify_successor(
        scenario,
        spec,
        &transition.successor,
        &encoded,
        action_stopped,
        symmetry,
        &mut environment,
    )?;
    let stopped = action_stopped || !classified.failed.is_empty();
    let key = classified.key(&encoded, stopped);
    let key = if constraints.is_empty() && actions.is_empty() {
        key
    } else {
        key.tagged(u8::from(stopped))
    };
    let Some((claim, _, held)) = seen
        .claim_with_fingerprint_until(&key, stop)
        .map_err(|error| engine_error(explorer, error))?
    else {
        return Ok(None);
    };
    spec_step!("worker_search_expand_next");
    let (encoded, key) = if held {
        (encoded.settled(), key.settled())
    } else {
        (encoded, key)
    };
    Ok(Some(Successor {
        transition,
        action_stopped,
        stopped,
        encoded,
        key,
        claim,
        held,
    }))
}

const CLASSIFICATION_SHARDS: usize = 16;
const CLASSIFICATION_BYTES: usize = (1 << 20) / CLASSIFICATION_SHARDS;
const CLASSIFICATION_ENTRIES: usize = 512 / CLASSIFICATION_SHARDS;

#[derive(Clone)]
pub(super) struct Classification {
    pub failed: Vec<String>,
    view: Option<EncodedState>,
    canonical: Option<EncodedState>,
}
impl Classification {
    pub(super) fn unclassified() -> Self {
        Self {
            failed: vec![],
            view: None,
            canonical: None,
        }
    }
    pub(super) fn key(&self, encoded: &EncodedState, stopped: bool) -> EncodedState {
        if !stopped && let Some(view) = &self.view {
            return view.clone();
        }
        self.canonical.as_ref().unwrap_or(encoded).clone()
    }
    pub(super) fn uses_raw(&self, stopped: bool) -> bool {
        self.canonical.is_none() && (stopped || self.view.is_none())
    }
    fn bytes(&self) -> usize {
        std::mem::size_of::<Self>()
            + self
                .failed
                .iter()
                .map(|s| s.len() + std::mem::size_of::<String>())
                .sum::<usize>()
            + self.view.as_ref().map_or(0, EncodedState::allocated_bytes)
            + self
                .canonical
                .as_ref()
                .map_or(0, EncodedState::allocated_bytes)
    }

    fn parked_heap_bytes(&self) -> usize {
        let failed = self
            .failed
            .iter()
            .fold(memory::vec_bytes(&self.failed), |sum, name| {
                sum.saturating_add(name.capacity())
            });
        failed
            .saturating_add(
                self.view
                    .as_ref()
                    .map_or(0, EncodedState::parked_heap_bytes),
            )
            .saturating_add(
                self.canonical
                    .as_ref()
                    .map_or(0, EncodedState::parked_heap_bytes),
            )
    }
}

#[derive(Default)]
pub(super) struct Classifications {
    shards: [Mutex<ClassificationTable>; CLASSIFICATION_SHARDS],
}
impl Classifications {
    fn shard(&self, encoded: &EncodedState) -> &Mutex<ClassificationTable> {
        #[cfg(feature = "native")]
        let hash = {
            let mut hasher = rustc_hash::FxHasher::default();
            encoded.hash(&mut hasher);
            hasher.finish()
        };
        #[cfg(not(feature = "native"))]
        let hash = fingerprint(encoded.as_bytes()).0;
        &self.shards[hash as usize % CLASSIFICATION_SHARDS]
    }

    pub(super) fn parked_bytes(&self) -> usize {
        self.shards.iter().fold(0usize, |sum, shard| {
            let shard = shard.lock_any();
            let tables = memory::eval_map_bytes(&shard.entries)
                .saturating_add(shard.scenario.capacity())
                .saturating_add(shard.spec.capacity());
            shard
                .entries
                .iter()
                .fold(sum.saturating_add(tables), |sum, (key, value)| {
                    sum.saturating_add(key.parked_heap_bytes())
                        .saturating_add(value.parked_heap_bytes())
                })
        })
    }

    #[cfg(test)]
    pub(super) fn len(&self) -> usize {
        self.shards
            .iter()
            .map(|shard| shard.lock_any().entries.len())
            .sum()
    }
}

#[derive(Default)]
struct ClassificationTable {
    scenario: String,
    spec: String,
    group: u64,
    entries: HashMap<EncodedState, Classification>,
    bytes: usize,
}

impl ClassificationTable {
    fn set_context(&mut self, scenario: &str, spec: &str, group: u64) {
        if self.scenario != scenario || self.spec != spec || self.group != group {
            self.entries.clear();
            self.bytes = 0;
            self.scenario = scenario.into();
            self.spec = spec.into();
            self.group = group;
        }
    }

    fn remember(&mut self, encoded: &EncodedState, classified: &Classification) {
        let bytes = encoded.allocated_bytes() + classified.bytes();
        if bytes <= CLASSIFICATION_BYTES {
            if self.entries.len() >= CLASSIFICATION_ENTRIES
                || self.bytes + bytes > CLASSIFICATION_BYTES
            {
                self.entries.clear();
                self.bytes = 0;
            }
            if let Some(previous) = self.entries.insert(encoded.clone(), classified.clone()) {
                self.bytes -= encoded.allocated_bytes() + previous.bytes();
            }
            self.bytes += bytes;
        }
    }
}

impl<'a> Explorer<'a> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn classify_successor(
        &self,
        scenario: &str,
        spec: &str,
        state: &State<'a>,
        encoded: &EncodedState,
        action_stopped: bool,
        symmetry: Option<&SymmetryGroup>,
        environment: &mut Environment<'a>,
    ) -> Result<Classification, RuntimeError> {
        crate::count!(successor_classifications);
        let (constraints, _, view) = self.spec_clauses(spec);
        if constraints.is_empty() && view.is_none() && symmetry.is_none() {
            return Ok(Classification::unclassified());
        }
        if self.no_classification_cache {
            #[cfg(test)]
            CLASSIFICATIONS.with(|count| count.set(count.get() + 1));
            let failed = self.failed_constraints(spec, state, environment)?;
            let view = self.view_key(spec, state, environment)?;
            let stopped = action_stopped || !failed.is_empty();
            let canonical = symmetry
                .filter(|_| stopped || view.is_none())
                .map(|group| self.cached_canonical(scenario, spec, group, state, encoded));
            return Ok(Classification {
                failed,
                view,
                canonical,
            });
        }
        let shard = self.classifications.shard(encoded);
        let group = symmetry.map_or(0, |group| group.id);
        let cached = {
            let mut cache = shard.lock_any();
            cache.set_context(scenario, spec, group);
            cache.entries.get(encoded).cloned()
        };
        let mut classified = if let Some(result) = cached {
            crate::count!(classification_cache_hits);
            let stopped = action_stopped || !result.failed.is_empty();
            if symmetry.is_none()
                || result.canonical.is_some()
                || (!stopped && result.view.is_some())
            {
                return Ok(result);
            }
            result
        } else {
            #[cfg(test)]
            CLASSIFICATIONS.with(|count| count.set(count.get() + 1));
            Classification {
                failed: self.failed_constraints(spec, state, environment)?,
                view: self.view_key(spec, state, environment)?,
                canonical: None,
            }
        };
        let stopped = action_stopped || !classified.failed.is_empty();
        if (stopped || classified.view.is_none()) && classified.canonical.is_none() {
            classified.canonical = symmetry.map(|group| group.canonical_from(state, encoded));
        }
        let mut cache = shard.lock_any();
        cache.set_context(scenario, spec, group);
        cache.remember(encoded, &classified);
        Ok(classified)
    }

    fn cached_canonical(
        &self,
        scenario: &str,
        spec: &str,
        group: &SymmetryGroup,
        state: &State<'a>,
        encoded: &EncodedState,
    ) -> EncodedState {
        let shard = self.classifications.shard(encoded);
        {
            let mut cache = shard.lock_any();
            cache.set_context(scenario, spec, group.id);
            if let Some(canonical) = cache.entries.get(encoded).and_then(|e| e.canonical.clone()) {
                return canonical;
            }
        }
        let canonical = group.canonical_from(state, encoded);
        let classified = Classification {
            failed: vec![],
            view: None,
            canonical: Some(canonical.clone()),
        };
        let mut cache = shard.lock_any();
        cache.set_context(scenario, spec, group.id);
        cache.remember(encoded, &classified);
        canonical
    }

    pub(super) fn cached_constraints(
        &self,
        scenario: &str,
        spec: &str,
        encoded: &EncodedState,
    ) -> Option<Vec<String>> {
        if self.no_classification_cache {
            return None;
        }
        let cache = self.classifications.shard(encoded).lock_any();
        (cache.scenario == scenario && cache.spec == spec)
            .then(|| cache.entries.get(encoded).map(|value| value.failed.clone()))
            .flatten()
    }
}

#[cfg(test)]
thread_local! {
    pub(super) static CLASSIFICATIONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}
