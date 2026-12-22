use super::*;
use crate::explore::worker_panic::LockAny;

impl<'model> Search<'_, 'model> {
    #[inline]
    pub(super) fn discovery(&self) -> bool {
        (discovery_modes(self.options) && self.renum.is_none())
            || (self.edge_data() && !self.at_once)
    }

    #[inline]
    pub(super) fn claim_ids(&self) -> bool {
        self.at_once
            || (!self.edge_data()
                && super::optimize::sorted_reason(self.options, false).is_none()
                && super::super::at_once_engine(self.options, false))
    }

    #[inline]
    pub(super) fn at_once_phase(&self) -> bool {
        self.at_once && !self.seen_disk.ram_left.load(Ordering::Relaxed) && !self.seen_disk.is_on()
    }

    #[inline]
    pub(super) fn renum_phase(&self) -> bool {
        self.renum.is_some()
            && !self.seen_disk.ram_left.load(Ordering::Relaxed)
            && !self.seen_disk.is_on()
    }

    #[inline]
    pub(super) fn ram_discovery(&self) -> bool {
        !self.at_once && self.renum.is_none() && ram_discovery_for(self.options, self.edge_data())
    }

    #[inline]
    pub(super) fn ram_phase(&self) -> bool {
        self.ram_discovery()
            && !self.seen_disk.ram_left.load(Ordering::Relaxed)
            && !self.seen_disk.is_on()
    }

    pub(super) fn leave_ram_if_wide(&self, shared: &mut Shared<'model>, positions: usize) {
        if !self.ram_phase()
            || !self.options.seen_disk_possible()
            || self.options.workers < 2
            || positions <= seen::settings::ram_wide().unwrap_or(RAM_WIDE)
            || self.seen_disk.ram_stay.load(Ordering::Relaxed)
        {
            return;
        }
        self.leave_ram(shared, "wide");
    }

    pub(super) fn leave_ram_if_spilled(&self, shared: &mut Shared<'model>) {
        if (self.ram_phase() || self.at_once_phase() || self.renum_phase())
            && self.options.seen_disk_possible()
            && !self.seen_disk.ram_stay.load(Ordering::Relaxed)
            && shared.graph.spill.is_some()
        {
            self.leave_ram(shared, "spill");
        }
    }

    pub(super) fn entry_tables_bytes(&self) -> u64 {
        if !self.edge_data()
            || self.options.disabled_optimizations.entry_id_charge
            || !self.options.seen_disk_possible()
            || self.seen_disk.ram_stay.load(Ordering::Relaxed)
            || self.seen_disk.ram_left.load(Ordering::Relaxed)
            || self.seen_disk.is_on()
        {
            return 0;
        }
        let exact = self.seen.is_exact();
        entry_tables_bytes(
            self.next_id.load(Ordering::Relaxed),
            !exact || !self.at_once,
        )
    }

    fn leave_ram(&self, shared: &mut Shared<'model>, rule: &'static str) {
        self.seen_disk.ram_left.store(true, Ordering::Relaxed);
        if spill_state_tables(&mut shared.graph, self.options, self.seen, self.uses_keys).is_err() {
            self.seen_disk.ram_left.store(false, Ordering::Relaxed);
            self.seen_disk.ram_stay.store(true, Ordering::Relaxed);
            return;
        }
        if self.stop_with_shared(shared) {
            return;
        }
        let mut ids = if self.at_once && !self.seen.is_exact() {
            self.seen.flat_ids_list()
        } else {
            self.seen_disk.take_ram_ids()
        };
        let list_bytes = ids.capacity() * std::mem::size_of::<(Fingerprint, u32)>();
        memory::add_seen_entry_ids(list_bytes);
        memory::observation::event(
            &shared.graph,
            self.seen,
            shared.frontier_bytes,
            self.memory_limit,
            "seen_entry_ids",
        );
        memory::sub_seen_entry_ids(list_bytes);
        let entry = match (self.edge_data(), self.seen.is_exact()) {
            (false, _) => seen::EntryIds::No,
            (true, true) => seen::EntryIds::Rows,
            (true, false) => seen::EntryIds::Fingerprints(std::mem::take(&mut ids)),
        };
        drop(ids);
        let entered = self.enter_candidate_mode(shared, rule, entry);
        if let Err(error) = entered {
            self.stop_seen(shared, error);
        }
    }

    pub(super) fn start_discovery(
        &self,
        shared: &mut Shared<'model>,
        initial_ids: Vec<(Fingerprint, u32)>,
        initial: &[(usize, EncodedState)],
    ) {
        if self.discovery() && self.ram_discovery() {
            if self.edge_data() {
                if self.seen.is_exact() {
                    let mut keyed: Vec<(Fingerprint, EncodedState, u32)> = Vec::new();
                    for (id, state) in initial {
                        let key = if self.uses_keys {
                            match shared.graph.keys.get(*id) {
                                Ok(key) => key,
                                Err(error) => {
                                    shared.graph.error = Some(engine_error(self.explorer, error));
                                    self.stopped.store(true, Ordering::Relaxed);
                                    return;
                                }
                            }
                        } else {
                            state.clone()
                        };
                        keyed.push((self.seen.key_fingerprint(&key), key, *id as u32));
                    }
                    self.seen_disk
                        .note_ram_ids(keyed.iter().map(|(fp, key, id)| (*fp, key.as_bytes(), *id)));
                } else {
                    self.seen_disk
                        .note_ram_ids(initial_ids.iter().map(|&(fp, id)| (fp, &[][..], id)));
                }
            }
            return;
        }
        if !self.discovery() || self.stopped.load(Ordering::Relaxed) {
            return;
        }
        if let Err(error) =
            spill_state_tables(&mut shared.graph, self.options, self.seen, self.uses_keys)
        {
            shared.graph.error = Some(engine_error(self.explorer, error));
            self.stopped.store(true, Ordering::Relaxed);
            return;
        }
        if self.stop_with_shared(shared) {
            return;
        }
        if let Err(error) = {
            let ids = match (self.edge_data(), self.seen.is_exact()) {
                (false, _) => seen::EntryIds::No,
                (true, true) => seen::EntryIds::Rows,
                (true, false) => seen::EntryIds::Fingerprints(initial_ids),
            };
            self.enter_candidate_mode(shared, "discovery", ids)
        } {
            self.stop_seen(shared, error);
        }
    }
}

impl<'model> Search<'_, 'model> {
    pub(super) fn parity_stop(
        &self,
        level_start: Option<usize>,
        transitions_before: usize,
    ) -> bool {
        let Some(level_start) = level_start else {
            return false;
        };
        if !self.options.tlc_parity || self.stopped.load(Ordering::Relaxed) {
            return false;
        }
        let mut shared = self.shared.lock_any();
        if !search_lifecycle::parity_decided(
            self.explorer,
            &shared.graph,
            self.options,
            self.spec,
            level_start,
        ) {
            return false;
        }
        shared.graph.transitions = transitions_before;
        self.stopped.store(true, Ordering::Relaxed);
        true
    }
}

const RAM_WIDE: usize = 512;

pub(in crate::explore) fn ram_discovery_for(options: &Options, edge_data: bool) -> bool {
    (discovery_modes(options) || edge_data)
        && !options.disabled_optimizations.ram_levels
        && cfg!(feature = "native")
        && !options.disabled_optimizations.seen_disk
}

pub(in crate::explore) fn at_once_route(
    options: &Options,
    needs_liveness: bool,
    view_probe: bool,
) -> bool {
    (needs_liveness || options.graph || view_probe)
        && super::optimize::sorted_reason(options, view_probe).is_none()
        && super::super::at_once_engine(options, needs_liveness)
}

#[inline]
pub(in crate::explore) fn discovery_modes(options: &Options) -> bool {
    options.deterministic || options.tlc_parity
}

pub(in crate::explore) fn discovery_possible(options: &Options) -> bool {
    cfg!(all(feature = "native", not(target_arch = "wasm32")))
        && options.seen_disk_possible()
        && spill_folder_possible(options)
}

fn spill_folder_possible(options: &Options) -> bool {
    match NativeSpill::new(options) {
        Ok(_) => true,
        Err(error) => {
            static SAID: std::sync::Once = std::sync::Once::new();
            SAID.call_once(|| {
                eprintln!(
                    "note: the spill folder cannot be made ({error}); \
                     --deterministic and --tlc-parity run with the seen set in memory"
                )
            });
            false
        }
    }
}

pub(super) fn entry_tables_bytes(states: usize, list: bool) -> u64 {
    if list {
        (states * std::mem::size_of::<(Fingerprint, u32)>()) as u64
    } else {
        0
    }
}
