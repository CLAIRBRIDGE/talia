use super::lifted::timed_out_parts;
use super::*;
use crate::explore::worker_panic::LockAny;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

const STATE_RUN: usize = 4096;
const PAR_MAX: usize = 64;

impl<'a> AtomValues<'a> {
    pub(super) fn evaluate_states(
        store: &FormulaStore<'_, 'a>,
        graph: &Graph<'a>,
        thread: Option<&PropertyThread<'a>>,
        ids: &HashMap<ExpressionRef<'a>, usize>,
        indices: &[Option<Value<'a>>],
    ) -> Result<TruthValues<'a>, RuntimeError> {
        let mut values = TruthValues::new(graph.states.len(), indices, ids.len());
        let stride = values.stride();
        let total = graph.states.len();
        let by_runs = !graph.fingerprint_only && graph.states.exact_on_disk();
        let (states, fingerprint_only) = (&graph.states, graph.fingerprint_only);
        let (deadline, cell, poll) = (
            graph.deadline,
            &graph.liveness_deadline,
            graph.liveness_poll,
        );
        let timed = || timed_out_parts(deadline, cell, poll);
        let runs = Mutex::new(
            values
                .raw_mut()
                .chunks_mut((STATE_RUN * stride).max(1))
                .enumerate(),
        );
        let failed_at = AtomicUsize::new(usize::MAX);
        let failure: Mutex<Option<(usize, RuntimeError)>> = Mutex::new(None);
        let runs_done = AtomicUsize::new(0);
        let process = |fetch: &dyn Fn(usize) -> Result<State<'a>, RuntimeError>| {
            let fail = |state_id: usize, error: RuntimeError| {
                failed_at.fetch_min(state_id, Ordering::Relaxed);
                let mut held = failure.lock_any();
                if held.as_ref().is_none_or(|(at, _)| state_id < *at) {
                    *held = Some((state_id, error));
                }
            };
            let mut environment = match store.explorer.scenario_environment(store.scenario) {
                Ok(environment) => environment,
                Err(error) => {
                    fail(0, error);
                    return;
                }
            };
            loop {
                let next = runs.lock_any().next();
                let Some((run_index, out)) = next else { break };
                let first = run_index * STATE_RUN;
                if first >= failed_at.load(Ordering::Relaxed) {
                    break;
                }
                #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
                crate::explore::search::stop_atoms_for_test();
                let count = (total - first).min(STATE_RUN);
                let run: Vec<EncodedState> = if by_runs {
                    match states.read_run(first, count) {
                        Ok(run) => run,
                        Err(message) => {
                            fail(first, engine_error(store.explorer, message));
                            break;
                        }
                    }
                } else {
                    Vec::new()
                };
                let mut run_ok = true;
                for offset in 0..count {
                    let state_id = first + offset;
                    if timed() {
                        run_ok = false;
                        fail(
                            state_id,
                            engine_error(
                                store.explorer,
                                "native liveness checking timed out".into(),
                            ),
                        );
                        break;
                    }
                    let state = if by_runs {
                        Ok(run[offset].decode_in(store.explorer))
                    } else {
                        fetch(state_id)
                    };
                    let done = state.and_then(|state| {
                        Self::evaluate_state(
                            store,
                            thread,
                            ids,
                            indices,
                            &state,
                            &mut environment,
                            &mut out[offset * stride..(offset + 1) * stride],
                        )
                    });
                    if let Err(error) = done {
                        run_ok = false;
                        fail(state_id, error);
                        break;
                    }
                }
                if run_ok {
                    runs_done.fetch_add(1, Ordering::Relaxed);
                }
            }
        };
        let leased = |fetch: &dyn Fn(usize) -> Result<State<'a>, RuntimeError>| {
            store.explorer.with_worker_caches(|| process(fetch))
        };
        let slot = crate::panic_net::current().unwrap_or_default();
        let panicked: Mutex<Option<String>> = Mutex::new(None);
        let catching = |body: &dyn Fn()| {
            if let Err(message) =
                crate::panic_net::guarded(&slot, "a thread that evaluates the atoms", body)
            {
                failed_at.store(0, Ordering::Relaxed);
                panicked.lock_any().get_or_insert(message);
            }
        };
        let guarded = |fetch: &dyn Fn(usize) -> Result<State<'a>, RuntimeError>| {
            catching(&|| leased(fetch));
        };
        if fingerprint_only {
            catching(&|| process(&|state_id| graph_state(store.explorer, graph, state_id)));
        } else {
            let fetch = |state_id: usize| {
                states
                    .get(state_id)
                    .map(|state| state.decode_in(store.explorer))
                    .map_err(|message| engine_error(store.explorer, message))
            };
            let threads = graph
                .atom_workers
                .max(1)
                .min(total.div_ceil(STATE_RUN))
                .min(PAR_MAX);
            #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
            crate::observe::engine_event(
                "atoms_threads",
                || serde_json::json!({ "threads": threads, "states": total, "runs": total.div_ceil(STATE_RUN) }),
            );
            if threads <= 1 {
                catching(&|| process(&fetch));
            } else {
                std::thread::scope(|scope| {
                    let handles: Vec<_> = (1..threads)
                        .filter_map(|_| {
                            crate::trace::spawn_native(scope, "talia-native-atoms", || {
                                guarded(&fetch)
                            })
                        })
                        .collect();
                    guarded(&fetch);
                    for handle in handles {
                        let _ = handle.join();
                    }
                });
            }
        }
        let panicked = panicked.into_inner().unwrap();
        let result = if let Some(message) = &panicked {
            Err(engine_error(store.explorer, message.clone()))
        } else {
            match failure.into_inner().unwrap() {
                Some((_, error)) => Err(error),
                None => Ok(values),
            }
        };
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        crate::observe::engine_event("atoms_pass", || {
            serde_json::json!({
                "runs": total.div_ceil(STATE_RUN),
                "runs_done": runs_done.load(Ordering::Relaxed),
                "column": if result.is_ok() { "complete" } else { "none" },
                "panicked": panicked.is_some(),
            })
        });
        result
    }

    fn evaluate_state(
        store: &FormulaStore<'_, 'a>,
        thread: Option<&PropertyThread<'a>>,
        ids: &HashMap<ExpressionRef<'a>, usize>,
        indices: &[Option<Value<'a>>],
        state: &State<'a>,
        environment: &mut Environment<'a>,
        out: &mut [bool],
    ) -> Result<(), RuntimeError> {
        let atom_count = ids.len();
        for (position, index) in indices.iter().enumerate() {
            for (expression, atom_id) in ids {
                let mut expression = expression.clone();
                if let (Some(thread), Some(index)) = (thread, index) {
                    expression
                        .bindings
                        .retain(|(symbol, _)| *symbol != thread.binder);
                    expression.bindings.push((thread.binder, *index));
                    expression.bindings.sort_by_key(|(symbol, _)| *symbol);
                }
                let value = store.eval_reusing(&expression, Some(state), environment)?;
                let Value::Bool(value) = value else {
                    return Err(RuntimeError {
                        stop: None,
                        message: "temporal atom did not evaluate to Boolean".into(),
                        source: store
                            .explorer
                            .model
                            .expression(expression.id)
                            .origin
                            .clone(),
                    });
                };
                out[position * atom_count + *atom_id] = value;
            }
        }
        Ok(())
    }
}
