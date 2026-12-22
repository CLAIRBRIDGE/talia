use super::renumber::key_of;
use super::*;

pub(super) struct ViewBetter {
    pub(super) target: usize,
    pub(super) key: u64,
    pub(super) bytes: EncodedState,
    pub(super) checked: Result<checks::Checked, RuntimeError>,
}

impl<'model> Search<'_, 'model> {
    pub(super) fn offer_view_state(
        &self,
        source: usize,
        t: usize,
        before: &State<'model>,
        successor: &mut successor::Prepared<'model>,
        memo: Option<&mut encoding::parts::Memo>,
        bytes: &[u8],
        store: &mut WorkerStore<'model>,
    ) {
        if !self
            .edges
            .as_ref()
            .is_some_and(live::EdgeHooks::view_witness_on)
        {
            return;
        }
        if successor.stopped {
            return;
        }
        let successor::Claim::Entry(claim) = &successor.claim else {
            return;
        };
        let Some(target) = claim.id() else {
            return;
        };
        crate::ledger_scope!(RenumberView);
        if successor.encoded.is_none() {
            successor.encoded = Some(
                memo.expect("deferred encoding uses a memo")
                    .materialize(bytes)
                    .settled(),
            );
        }
        let row = successor.encoded.clone().expect("encoded just above");
        let checked = checks::successor(self, before, &successor.transition);
        store.view_better.push(ViewBetter {
            target,
            key: key_of(source, t as u32),
            bytes: row,
            checked,
        });
    }

    pub(super) fn replace_view_states(
        &self,
        shared: &mut Shared<'model>,
        pending: &mut [Vec<PendingState>],
        parts: &mut [Vec<FrontierEntry<'model>>],
        start: usize,
        by_old: &[u64],
    ) -> Result<(), RuntimeError> {
        crate::ledger_scope!(RenumberView);
        let list = std::mem::take(&mut shared.joined.view_better);
        if list.is_empty() {
            return Ok(());
        }
        let mut best: HashMap<usize, ViewBetter> = HashMap::default();
        for one in list {
            match best.get(&one.target) {
                Some(held) if held.key <= one.key => {}
                _ => {
                    best.insert(one.target, one);
                }
            }
        }
        let mut frontier: HashMap<usize, EncodedState> = HashMap::default();
        let mut records: Vec<(usize, Option<checks::Checked>)> = vec![];
        for stored in pending.iter_mut().flatten() {
            let Some(better) = best.get(&stored.id) else {
                continue;
            };
            let source = stored.parent.state.get() as usize - 1;
            let stored_key = key_of(source, stored.idx);
            if better.key >= stored_key {
                continue;
            }
            let smallest = by_old[stored.id - start];
            if better.key != smallest {
                return Err(engine_error(
                    self.explorer,
                    format!(
                        "renumber: the state {} of a view class has the smallest key {smallest:#x} but the claimant that kept its state has {:#x}",
                        stored.id, better.key
                    ),
                ));
            }
            let better = best.remove(&stored.id).expect("looked up above");
            let checked = match better.checked {
                Ok(checked) => {
                    (!checked.structural || !checked.properties.is_empty()).then_some(checked)
                }
                Err(error) => {
                    shared.graph.error.get_or_insert(error);
                    self.stopped.store(true, Ordering::Relaxed);
                    None
                }
            };
            stored.state = Row::new(&better.bytes, self.options.fingerprint);
            stored.shared = stored.state.state().map_or(0, |state| {
                memory::shared_row_bytes(state, stored.key.as_ref(), None)
            });
            if stored.captured.is_some() {
                stored.captured = Some(better.bytes.clone());
            }
            frontier.insert(stored.id, better.bytes);
            records.push((stored.id, checked));
        }
        if frontier.is_empty() {
            return Ok(());
        }
        for entry in parts.iter_mut().flatten() {
            if let Some(bytes) = frontier.get(&entry.0) {
                entry.1 = bytes.clone();
                entry.2 = None;
            }
        }
        crate::observe::engine_event(
            "view_keep",
            || serde_json::json!({ "start": start, "replaced": records.len() }),
        );
        self.replace_state_records(records);
        Ok(())
    }

    pub(super) fn note_edge_hold(&self, shared: &Shared<'model>, at_once: &Vec<live::AtOnceEdge>) {
        #[cfg(feature = "counters")]
        crate::observe::engine_event("edge_hold", || {
            serde_json::json!({
                "worker_len": at_once.len(), "worker_cap": at_once.capacity(),
                "shared_len": shared.at_once_edges.len(), "shared_cap": shared.at_once_edges.capacity(),
                "row_bytes": std::mem::size_of::<live::AtOnceEdge>(),
                "payload_bytes": at_once.iter().map(live::AtOnceEdge::payload_len).sum::<usize>(),
            })
        });
        #[cfg(not(feature = "counters"))]
        let _ = (shared, at_once);
    }
}
