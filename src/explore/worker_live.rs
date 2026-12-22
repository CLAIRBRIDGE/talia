use super::*;
use crate::explore::liveness::{EdgeBuilder, EdgeStep};
use crate::explore::view_probe::ViewProbe;
use crate::explore::worker_panic::LockAny;
use std::sync::Mutex;

struct LiveEdges<'m> {
    builder: EdgeBuilder<'m>,
    conditions: Vec<liveness::FairCondition<'m>>,
}

pub(super) struct AtOnceEdge {
    source: u32,
    t: u32,
    target: u32,
    payload: Box<[u8]>,
}

impl AtOnceEdge {
    #[cfg(feature = "counters")]
    pub(super) fn payload_len(&self) -> usize {
        self.payload.len()
    }
}

pub(super) struct EdgeHooks<'m> {
    live: Option<LiveEdges<'m>>,
    capture: bool,
    view: Option<Mutex<ViewProbe<'m>>>,
    has_view: bool,
}

impl<'m> EdgeHooks<'m> {
    pub(super) fn at_once_ok(&self) -> bool {
        true
    }

    pub(super) fn view_witness_on(&self) -> bool {
        self.view.is_some()
    }

    pub(super) fn new(
        explorer: &Explorer<'m>,
        graph: &mut Graph<'m>,
        spec: &str,
        scenario: &str,
        needs_liveness: bool,
        conditions: Vec<liveness::FairCondition<'m>>,
        has_view: bool,
        symmetric: bool,
        options: &Options,
    ) -> Option<Self> {
        let variables = explorer.model.states.len();
        let live = needs_liveness.then(|| {
            let builder = match graph.liveness_atoms.as_ref() {
                Some(atoms) => atoms.edge_builder(&conditions, !graph.edge_rows_dropped, variables),
                None => {
                    EdgeBuilder::standalone(scenario, &conditions, variables, has_view, symmetric)
                }
            };
            if !graph.edge_rows_dropped && conditions.len() < crate::explore::liveness::TAKEN_BITS {
                graph.keep_edge_rows_on_disk(&conditions, variables);
            }
            LiveEdges {
                builder,
                conditions,
            }
        });
        let capture = graph.capture.is_some();
        let probe = ViewProbe::new(explorer, spec, has_view, options);
        let view = probe.is_on().then(|| Mutex::new(probe));
        (live.is_some() || capture || view.is_some()).then_some(Self {
            live,
            capture,
            view,
            has_view,
        })
    }

    pub(super) fn needs_liveness(&self) -> bool {
        self.live.is_some()
    }

    pub(super) fn fairness_roots(&self) -> Vec<liveness::FairCondition<'m>> {
        let mut roots = Vec::new();
        if let Some(live) = &self.live {
            roots.extend(live.conditions.iter().cloned());
        }
        if let Some(view) = &self.view {
            roots.extend(view.lock_any().fairness_conditions().iter().cloned());
        }
        roots
    }
}

fn split_payload<'p>(hooks: &EdgeHooks<'_>, payload: &'p [u8]) -> Result<[&'p [u8]; 3], String> {
    let short = || "an edge payload is shorter than its parts".to_string();
    let mut rest = payload;
    let mut take = |n: usize| -> Result<&'p [u8], String> {
        if rest.len() < n {
            return Err(short());
        }
        let (head, tail) = rest.split_at(n);
        rest = tail;
        Ok(head)
    };
    let capture = if hooks.capture {
        take(crate::explore::graph_capture::PAYLOAD_PREFIX)?
    } else {
        &[]
    };
    let live = if hooks.live.is_some() {
        let length = u32::from_le_bytes(take(4)?.try_into().unwrap()) as usize;
        take(length)?
    } else {
        &[]
    };
    let view = if hooks.view.is_some() { rest } else { &[] };
    Ok([capture, live, view])
}

impl<'model> Search<'_, 'model> {
    pub(super) fn fairness_roots(&self) -> Vec<liveness::FairCondition<'model>> {
        self.edges
            .as_ref()
            .map_or_else(Vec::new, EdgeHooks::fairness_roots)
    }

    #[inline]
    pub(super) fn captures_graph(&self) -> bool {
        self.edges.as_ref().is_some_and(|hooks| hooks.capture)
    }

    pub(super) fn edge_data(&self) -> bool {
        self.edges.is_some()
    }

    pub(super) fn state_published(&self, graph: &mut Graph<'model>, stored: &PendingState) {
        let Some(hooks) = &self.edges else {
            return;
        };
        if !hooks.capture && hooks.live.is_none() {
            return;
        }
        let _timer = disk::HookTimer::state_published(&self.disk, self.seen.diag);
        let Some(encoded) = stored.state.state().or(stored.captured.as_ref()) else {
            graph.error = Some(engine_error(
                self.explorer,
                format!(
                    "state {} has no encoding for the graph or the liveness facts",
                    stored.id
                ),
            ));
            self.stopped.store(true, Ordering::Relaxed);
            return;
        };
        let stopped = graph.constraint_stopped.contains(&stored.id);
        search_setup::capture_state(self.explorer, graph, encoded, stopped);
        if hooks.live.is_some() {
            graph.liveness_state(self.explorer, stored.id, encoded);
        }
    }

    pub(super) fn push_edge(
        &self,
        id: usize,
        t: usize,
        before: &State<'model>,
        successor: &successor::Prepared<'model>,
        store: &mut WorkerStore<'model>,
    ) -> Result<(), RuntimeError> {
        let Some(hooks) = &self.edges else {
            return Ok(());
        };
        let transition = &successor.transition;
        if transition.assertion.is_some() {
            return Ok(());
        }
        let _timer = disk::HookTimer::push_edge(&self.disk, self.seen.diag);
        crate::ledger_scope!(EdgePush);
        let label = if hooks.capture || hooks.live.is_some() {
            let mut shared = self.shared.lock_any();
            let Shared { graph, labels, .. } = &mut *shared;
            Some(transitions::intern_label(
                transition,
                &mut graph.labels,
                labels,
            ))
        } else {
            None
        };
        let encoded_after = match &successor.encoded {
            Some(encoded) => encoded.clone(),
            None => EncodedState::encode(&transition.successor),
        };
        let mut payload = Vec::new();
        if hooks.capture {
            payload.extend_from_slice(&crate::explore::graph_capture::edge_payload(
                label.expect("capture label"),
            ));
        }
        if let Some(live) = &hooks.live {
            let step = EdgeStep {
                source: id,
                t: t as u32,
                before,
                after: &transition.successor,
                encoded_after: &encoded_after,
                instances: &transition.instances,
                label,
                changes_state: transition.successor != *before,
                into_stopped: successor.stopped,
                concrete: hooks.has_view.then_some(&encoded_after),
            };
            crate::ledger_scope!(EdgeFair);
            let cache = store.fair_cache.get_or_insert_with(|| {
                #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
                let cache =
                    fairness_cache::Successors::for_worker(self.memory_limit, self.options.workers);
                #[cfg(not(all(feature = "native", not(target_arch = "wasm32"))))]
                let cache = fairness_cache::Successors::new(self.memory_limit);
                cache
            });
            let bytes = live
                .builder
                .payload(self.explorer, &live.conditions, &step, cache)?;
            let length = crate::explore::id_limit::payload_bytes(bytes.len())
                .map_err(|error| engine_error(self.explorer, error))?;
            payload.extend_from_slice(&length.to_le_bytes());
            payload.extend_from_slice(&bytes);
        }
        if hooks.view.is_some() {
            payload.extend_from_slice(encoded_after.as_bytes());
        }
        crate::ledger_scope!(EdgeRows);
        if self.at_once_phase()
            && let Some(target) = storage::claim_id(&successor.claim)
        {
            let target = target as u32;
            if seen::trace_enabled() {
                seen::trace_at_once(
                    id as u32,
                    t as u32,
                    target,
                    seen::fp_word(successor.fingerprint),
                    successor
                        .key
                        .as_ref()
                        .map_or(&[][..], EncodedState::as_bytes),
                );
            }
            self.disk
                .count_bytes(std::mem::size_of::<AtOnceEdge>() + payload.len());
            store.at_once.push(AtOnceEdge {
                source: id as u32,
                t: t as u32,
                target,
                payload: payload.into_boxed_slice(),
            });
            return Ok(());
        }
        let allocated = store.edges.push(seen::EdgeRow {
            source: id as u32,
            t: t as u32,
            target_fp: seen::fp_word(successor.fingerprint),
            target_key: self
                .seen
                .is_exact()
                .then(|| successor.key.as_ref().expect("exact edge key").clone()),
            payload: payload.into_boxed_slice(),
        });
        self.disk.count_bytes(allocated);
        Ok(())
    }

    pub(super) fn record_stop(&self, graph: &mut Graph<'model>) {
        if !search_lifecycle::check_stop(graph, self.options, self.started, self.limit, false) {
            graph.incomplete = true;
        }
    }

    pub(super) fn edges_level_end(&self, level: usize, sources_end: usize) {
        let Some(hooks) = &self.edges else {
            return;
        };
        let mut shared = self.shared.lock_any();
        if self.stopped.load(Ordering::Relaxed) {
            shared.at_once_edges.clear();
            self.drop_edges(&mut shared);
            return;
        }
        let explorer = self.explorer;
        let mut deliver =
            |graph: &mut Graph<'model>, edge: seen::EdgeResolved| -> Result<(), String> {
                let [capture, live, view] = split_payload(hooks, &edge.payload)?;
                let (source, t) = (edge.source, edge.t);
                if hooks.capture {
                    let Graph {
                        capture: Some(capture_state),
                        labels,
                        ..
                    } = graph
                    else {
                        return Err("the graph has no capture".to_string());
                    };
                    capture_state.resolved_edge(explorer, labels, source, edge.target, capture)?;
                }
                if let Some(live_edges) = &hooks.live {
                    graph.push_resolved_edge(
                        explorer,
                        &live_edges.builder,
                        (source as usize, t),
                        edge.target,
                        live,
                    )?;
                }
                if let Some(probe) = &hooks.view {
                    probe.lock_any().deliver(
                        explorer,
                        self.scenario,
                        graph,
                        self.properties,
                        (source as usize, t as usize, edge.target as usize),
                        view,
                    );
                }
                Ok(())
            };
        let mut at_once = std::mem::take(&mut shared.at_once_edges);
        if let Some(perm) = shared.joined.perm.take() {
            for edge in &mut at_once {
                edge.target = perm.map(edge.target as usize) as u32;
            }
        }
        at_once.sort_unstable_by_key(|edge| (edge.source, edge.t));
        let mut at_once_end = Ok(seen::EdgeEnd::Delivered(0));
        for edge in at_once {
            let resolved = seen::EdgeResolved {
                source: edge.source,
                t: edge.t,
                target: edge.target,
                payload: edge.payload,
            };
            if let Err(error) = deliver(&mut shared.graph, resolved) {
                at_once_end = Err(error.into());
                break;
            }
        }
        let end = if at_once_end.is_err() {
            at_once_end
        } else if self.ram_phase() {
            self.resolve_edges_ram(&mut shared, &mut deliver)
        } else if self.at_once_phase() {
            Ok(seen::EdgeEnd::Delivered(0))
        } else {
            let mut lookup = self.id_lookup();
            self.resolve_edges_with(&mut shared, level, &mut lookup, &mut deliver)
        };
        match end {
            Ok(seen::EdgeEnd::Delivered(_)) => {}
            Ok(seen::EdgeEnd::Stopped) => {
                drop(shared);
                self.stop_search();
                return;
            }
            Err(error) => {
                self.stop_seen(&mut shared, error);
                return;
            }
        }
        if let Some(live) = &hooks.live {
            #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
            live.builder.report_faults(level);
            #[cfg(not(all(feature = "native", not(target_arch = "wasm32"))))]
            let _ = live;
            seen::stop_for_test('E');
            let stop = || self.stop_due();
            if shared.graph.liveness_level_end(sources_end, &stop) {
                let complete = shared.graph.states.len() == sources_end;
                self.record_stop(&mut shared.graph);
                shared.graph.liveness_cut = complete;
                self.stopped.store(true, Ordering::Relaxed);
            }
        }
    }
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
pub(in crate::explore) fn stop_atoms_for_test() {
    seen::stop_for_test('Q');
}
