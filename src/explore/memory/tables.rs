use super::*;
#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
use crate::explore::worker_panic::LockAny;

pub(in crate::explore) fn spill_state_tables<'a>(
    graph: &mut Graph<'a>,
    options: &Options,
    seen: &Visited,
    uses_keys: bool,
) -> Result<(), String> {
    if graph.spill.is_some() {
        return Ok(());
    }
    let diag_started = seen.diag.then(Instant::now);
    let resident_before = diag_started.and_then(|_| crate::memory::read_resident_bytes());
    let mut spill = NativeSpill::new(options)?;
    let trace = seen.is_flat() && options.seen_disk_possible();
    let folder = spill.path.clone();
    let state_path = spill.path.join(graph.states.spill_file_name());
    let key_path = spill.path.join("keys.bin");
    let rows = graph.states.fingerprint_bytes();
    let required = graph
        .states
        .disk_bytes()
        .saturating_add(graph.keys.disk_bytes())
        .saturating_add(if trace { rows / 16 * 12 } else { rows })
        .saturating_add(graph.state_bytes as u64)
        .saturating_add(graph.states.spill_offset_bytes())
        .saturating_add(graph.keys.spill_offset_bytes());
    spill.reserve(required, graph.states.len())?;
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    let _drop_scope = SpillTableDrop::new();
    graph.spill = Some(spill);
    let deadline = graph.deadline;
    let stop = || {
        crate::trace::interrupted()
            || deadline.is_some_and(|deadline| Instant::now() >= deadline)
            || options
                .budget
                .as_ref()
                .is_some_and(|budget| budget.expired())
    };
    let states = if trace {
        graph.states.spill_trace_until(&folder, &stop, options)?
    } else {
        graph.states.spill_until(state_path, &stop, options)?
    };
    let complete = states && graph.keys.spill_until(key_path, &stop, options)?;
    if complete {
        seen.spill_until(
            if uses_keys {
                &graph.keys
            } else {
                &graph.states
            },
            &stop,
        );
        graph.state_bytes = 0;
        graph.shared_bytes = 0;
    }
    if !complete || stop() {
        graph.incomplete = true;
        if crate::trace::interrupted() {
            graph.interrupted = true;
        } else {
            graph.timed_out = !options
                .budget
                .as_ref()
                .is_some_and(|budget| budget.expired());
        }
    }
    if !complete && graph.states.is_resident() && graph.keys.is_resident() {
        drop(graph.spill.take());
    }
    if let Some(started) = diag_started {
        crate::observe::engine_event("spill", || {
            serde_json::json!({
                "states": graph.states.len(),
                "bytes": graph.states.disk_bytes() + graph.keys.disk_bytes(),
                "ms": crate::observe::ms(started.elapsed()),
                "complete": complete,
                "resident_before": resident_before.unwrap_or(0),
                "resident_after": crate::memory::read_resident_bytes().unwrap_or(0),
                "slabs": row_slab::mapped_slabs(),
            })
        });
    }
    Ok(())
}

pub(in crate::explore) fn push_spilled_state<'a>(
    graph: &mut Graph<'a>,
    stored: Row,
    stored_key: Option<EncodedState>,
    index: u32,
) -> Result<(), String> {
    crate::ledger_scope!(Graph);
    let bytes = stored.bytes().len() as u64
        + graph.states.append_offset_bytes()
        + stored_key.as_ref().map_or(0, |key| {
            key.as_bytes().len() as u64 + graph.keys.append_offset_bytes()
        });
    if let Some(spill) = &mut graph.spill {
        spill.reserve(bytes, graph.states.len())?;
    }
    let states_before = graph.states.len();
    let keys_before = graph.keys.len();
    graph.states.push_indexed(stored, index)?;
    if let Some(stored_key) = stored_key
        && let Err(error) = graph.keys.push(Row::State(stored_key))
    {
        graph.states.keep_prefix(states_before);
        graph.keys.keep_prefix(keys_before);
        return Err(error);
    }
    Ok(())
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
pub(in crate::explore) fn close_cli_spill(graph: &mut Graph<'_>) {
    if cli_tables_active() && graph.spill.is_some() {
        crate::observe::engine_event("spill_close", || {
            serde_json::json!({
                "late_ms": graph
                    .deadline
                    .map_or(0.0, |end| crate::observe::ms(end.elapsed())),
            })
        });
        drop(std::mem::replace(&mut graph.states, StateTable::new()));
        drop(std::mem::replace(&mut graph.keys, StateTable::new()));
        drop(graph.spill.take());
    }
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
static CLI_DROP: Mutex<Vec<thread::JoinHandle<()>>> = Mutex::new(Vec::new());

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
static CLI_SPILL_DROP: Mutex<Vec<thread::JoinHandle<()>>> = Mutex::new(Vec::new());

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
pub(in crate::explore) fn retire_cli_spill(directory: storage::SpillDirectory) {
    if let Ok(handle) = thread::Builder::new()
        .name("talia-spill-drop".into())
        .spawn(move || drop(directory))
    {
        CLI_SPILL_DROP.lock_any().push(handle);
    }
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
fn wait_for_cli_spills() {
    let pending = std::mem::take(&mut *CLI_SPILL_DROP.lock_any());
    for handle in pending {
        let _ = handle.join();
    }
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
thread_local! {
    static CLI_TABLES_ACTIVE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
pub(in crate::explore) fn cli_tables_active() -> bool {
    CLI_TABLES_ACTIVE.with(|active| active.get())
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
pub(in crate::explore) fn wait_for_cli_tables() {
    let pending = std::mem::take(&mut *CLI_DROP.lock_any());
    for handle in pending {
        let _ = handle.join();
    }
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
fn retire_cli_table(value: impl Send + 'static) {
    if let Ok(handle) = thread::Builder::new()
        .name("talia-table-drop".into())
        .spawn(move || drop(value))
    {
        CLI_DROP.lock_any().push(handle);
    }
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
pub(in crate::explore) struct CliTableScope(bool);

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
impl CliTableScope {
    pub(in crate::explore) fn new(enabled: bool) -> Self {
        Self(CLI_TABLES_ACTIVE.with(|active| active.replace(enabled)))
    }
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
impl Drop for CliTableScope {
    fn drop(&mut self) {
        wait_for_cli_spills();
        CLI_TABLES_ACTIVE.with(|active| active.set(self.0));
    }
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
#[must_use]
pub struct CliExitTables {
    _scope: CliTableScope,
    active: bool,
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
impl Options {
    #[doc(hidden)]
    pub fn retain_cli_tables(enabled: bool) -> CliExitTables {
        CliExitTables {
            _scope: CliTableScope::new(enabled),
            active: enabled,
        }
    }
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
impl CliExitTables {
    pub fn forget_after_flush(mut self) {
        if self.active {
            wait_for_cli_spills();
            CLI_DROP.lock_any().clear();
            self.active = false;
        }
    }
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
impl Drop for CliExitTables {
    fn drop(&mut self) {
        if self.active {
            wait_for_cli_spills();
            wait_for_cli_tables();
        }
    }
}

pub(in crate::explore) struct CliTable(Option<Visited>);

impl CliTable {
    pub(in crate::explore) fn new(value: Visited) -> Self {
        Self(Some(value))
    }
}

impl std::ops::Deref for CliTable {
    type Target = Visited;

    fn deref(&self) -> &Visited {
        self.0.as_ref().unwrap()
    }
}

impl Drop for CliTable {
    fn drop(&mut self) {
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        if cli_tables_active() {
            self.0.as_mut().unwrap().close_disk();
            retire_cli_table(self.0.take().unwrap());
        }
    }
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
thread_local! {
    static SPILL_TABLE_DROP: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
struct SpillTableDrop;

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
impl SpillTableDrop {
    fn new() -> Self {
        SPILL_TABLE_DROP.with(|active| active.set(true));
        Self
    }
}

#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
impl Drop for SpillTableDrop {
    fn drop(&mut self) {
        SPILL_TABLE_DROP.with(|active| active.set(false));
    }
}

impl Drop for StateTable {
    fn drop(&mut self) {
        #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
        if let Self::Memory(states) = self
            && !states.is_empty()
            && !SPILL_TABLE_DROP.with(|active| active.get())
            && cli_tables_active()
        {
            retire_cli_table(std::mem::take(states));
        }
    }
}
