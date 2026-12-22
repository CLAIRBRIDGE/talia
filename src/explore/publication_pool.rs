use super::*;

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
struct Work<'a> {
    candidates: Arc<Vec<(usize, successor::Successor<'a>)>>,
    frontier: Arc<Vec<(usize, EncodedState)>>,
    range: std::ops::Range<usize>,
}

pub(in crate::explore) struct Pool<'a> {
    marker: std::marker::PhantomData<&'a ValueArena>,
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    workers: Vec<(
        std::sync::mpsc::Sender<Work<'a>>,
        std::sync::mpsc::Receiver<Vec<parallel_publication::Prepared<'a>>>,
    )>,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn with_pool<'a, R>(
    explorer: &Explorer<'a>,
    scenario: &str,
    conditions: &[liveness::FairCondition<'a>],
    options: &Options,
    memory_limit: Option<usize>,
    started: Instant,
    deadline: Option<Instant>,
    limit: Option<ExploreLimit<'_>>,
    enabled: bool,
    run: impl FnOnce(&mut Pool<'a>) -> R,
) -> R {
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    {
        thread::scope(|scope| {
            let mut pool = Pool {
                marker: std::marker::PhantomData,
                workers: Vec::new(),
            };
            if enabled {
                for _ in 0..options.workers {
                    let (sender, receiver) = std::sync::mpsc::channel::<Work<'a>>();
                    let (results, output) = std::sync::mpsc::channel();
                    let worker =
                        trace::spawn_native(scope, "talia-native-publication", move || {
                            let _encoding_scope = diagnostics::Scope::enter(explorer);
                            while let Ok(work) = receiver.recv() {
                                let prepared = explorer.with_worker_caches(|| {
                                    let mut decoded = HashMap::default();
                                    let mut cache = fairness_cache::Successors::for_worker(
                                        memory_limit,
                                        options.workers,
                                    );
                                    work.candidates[work.range.clone()]
                                        .iter()
                                        .map(|(id, successor)| {
                                            if search_lifecycle::stop_due(
                                                options, started, deadline, limit,
                                            ) || successor.transition.assertion.is_some()
                                            {
                                                return None;
                                            }
                                            let encoded = &successor.encoded;
                                            crate::spec_trace::spec_step!(
                                                "parallel_publication_edge",
                                                target = fingerprint(encoded.as_bytes()).0,
                                            );
                                            let before = decoded.entry(*id).or_insert_with(|| {
                                                let index = work
                                                    .frontier
                                                    .binary_search_by_key(id, |(id, _)| *id)
                                                    .expect("publication source is in frontier");
                                                work.frontier[index].1.decode_in(explorer)
                                            });
                                            Some(parallel_publication::edge(
                                                explorer,
                                                scenario,
                                                before,
                                                &successor.transition.successor,
                                                &successor.transition.instances,
                                                conditions,
                                                *id,
                                                encoded,
                                                &mut cache,
                                            ))
                                        })
                                        .collect::<Vec<_>>()
                                });
                                drop(work);
                                if results.send(prepared).is_err() {
                                    break;
                                }
                            }
                        });
                    if worker.is_none() {
                        break;
                    }
                    pool.workers.push((sender, output));
                }
                crate::observe::engine_event(
                    "publication_pool",
                    || serde_json::json!({ "workers": pool.workers.len() }),
                );
            }
            run(&mut pool)
        })
    }
    #[cfg(not(all(feature = "native", not(target_arch = "wasm32"))))]
    {
        let _ = (
            explorer,
            scenario,
            conditions,
            options,
            memory_limit,
            started,
            deadline,
            limit,
            enabled,
        );
        run(&mut Pool {
            marker: std::marker::PhantomData,
        })
    }
}

impl<'a> Pool<'a> {
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    pub fn prepare(
        &mut self,
        candidates: &mut Vec<(usize, successor::Successor<'a>)>,
        frontier: &Arc<Vec<(usize, EncodedState)>>,
    ) -> Option<Vec<parallel_publication::Prepared<'a>>> {
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        {
            if self.workers.is_empty() {
                return None;
            }
            if candidates.is_empty() {
                return Some(Vec::new());
            }
            debug_assert!(frontier.windows(2).all(|pair| pair[0].0 < pair[1].0));
            let workers = self.workers.len().min(candidates.len());
            let chunk = candidates.len().div_ceil(workers);
            let batch = Arc::new(std::mem::take(candidates));
            let mut active = 0;
            for (worker, start) in (0..batch.len()).step_by(chunk).enumerate() {
                self.workers[worker]
                    .0
                    .send(Work {
                        candidates: Arc::clone(&batch),
                        frontier: Arc::clone(frontier),
                        range: start..start.saturating_add(chunk).min(batch.len()),
                    })
                    .expect("native publication worker panicked");
                active += 1;
            }
            let mut prepared = Vec::with_capacity(batch.len());
            for (_, output) in &self.workers[..active] {
                prepared.append(&mut output.recv().expect("native publication worker panicked"));
            }
            *candidates = Arc::try_unwrap(batch)
                .unwrap_or_else(|_| panic!("native publication worker retained batch"));
            Some(prepared)
        }
        #[cfg(not(all(feature = "native", not(target_arch = "wasm32"))))]
        {
            let _ = (candidates, frontier);
            None
        }
    }
}

#[cfg(all(test, feature = "native", not(target_arch = "wasm32")))]
#[path = "publication_pool_tests.rs"]
mod tests;
