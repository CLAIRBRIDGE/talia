mod blocked_guards;
mod check_budget;
mod clock_note;
#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
mod codec_sites;
mod compiled_eval;
mod constants;
pub mod counters;
mod dependencies;
mod graph_capture;
mod io_sites;
#[cfg(feature = "counters")]
pub mod ledger;
mod worker_panic;
use crate::clock::Instant;
mod fairness_cache;
mod library_functions;
mod literal_values;
mod liveness;
pub(crate) use liveness::step_cannot_take;
mod order;
pub(crate) use order::PickRanks;
#[cfg(feature = "native")]
pub(crate) use order::{Name as OrderName, pick_ranks};
pub(crate) mod row_slab;
mod scenario_bindings;
mod stop_context;
use crate::{
    artifact::Job,
    ast::{self, DeclKind, ExprKind as AstExprKind, Outcome, Span},
    backend::core::{
        self, ActionId, ActionKind, Binary, Builtin, DefinitionKind, ExprId, ExprKind, Literal,
        Pattern, Phase, SymbolId, SymbolKind, Unary, ValueType, Write,
    },
    check::Checked,
    trace::{
        self, Actual, Argument, Change, JobReport, Report, Step, Trace, TransitionSite,
        TransitionSiteKind,
    },
};
#[cfg(feature = "native")]
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use stop_context::{StopCause, StopContext};
#[cfg(not(feature = "native"))]
type HashMap<K, V> = std::collections::HashMap<K, V>;
#[cfg(not(feature = "native"))]
type HashSet<T> = std::collections::HashSet<T>;
use std::{
    cmp::Ordering as CmpOrdering,
    fs::{self, File, OpenOptions},
    hash::{Hash, Hasher},
    io::{Read, Seek, SeekFrom, Write as IoWrite},
    path::PathBuf,
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, AtomicU64, Ordering},
    },
    thread,
    time::{Duration, SystemTime, UNIX_EPOCH},
};

pub(crate) const NATIVE_INTEGER_LIMIT: &str = "integer exceeds the native engine's 64-bit range";
pub const RECURSION_DEPTH_LIMIT: usize = 2_048;
pub const NATIVE_EVALUATION_STACK_BYTES: usize = 128 * 1024 * 1024;
static SPILL_ID: AtomicU64 = AtomicU64::new(0);

#[cfg(test)]
#[path = "fixture_arms_tests.rs"]
mod fixture_arms;
#[cfg(test)]
use fixture_arms::{
    incremental_encoding_disabled_for_fixture, level_compression_disabled_for_fixture,
};

mod state;
pub use state::{FunctionValue, State, Value};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct StoredState(EncodedState);

const INLINE_STATE_BYTES: usize = 15;

#[derive(Clone, Debug)]
enum EncodedState {
    Inline {
        len: u8,
        bytes: [u8; INLINE_STATE_BYTES],
    },
    Heap(row_slab::RowBlock),
    Tail(row_slab::RowBlock),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Fingerprint(u64, u64);

#[derive(Clone, Debug)]
pub struct RuntimeError {
    stop: Option<StopCause>,
    pub message: String,
    pub source: Span,
}

#[derive(Default)]
struct IntegerRangeTracker {
    seen: AtomicBool,
    first: Mutex<Option<(Span, i64)>>,
}

#[derive(Clone, Debug)]
pub struct Transition<'a> {
    pub action: SymbolId,
    pub arguments: Vec<(SymbolId, Value<'a>)>,
    pub source: Arc<Span>,
    edge: Arc<Span>,
    pub successor: State<'a>,
    instances: Arc<[ActionInstance<'a>]>,
    assertion: Option<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct TransitionLabel<'a> {
    action: SymbolId,
    arguments: Vec<(SymbolId, Value<'a>)>,
    source: Arc<Span>,
    edge: Arc<Span>,
    instances: Arc<[ActionInstance<'a>]>,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct ActionInstance<'a> {
    symbol: SymbolId,
    arguments: Vec<Value<'a>>,
}

#[derive(Clone)]
struct Leaf<'a> {
    symbol: SymbolId,
    site_symbol: SymbolId,
    arguments: Vec<Value<'a>>,
    bindings: Vec<(SymbolId, Value<'a>)>,
    instances: Vec<ActionInstance<'a>>,
}

pub struct Explorer<'a> {
    stop: Option<StopContext<'a>>,
    arena: &'a ValueArena,
    value_collection: bool,
    next_value_collection: std::sync::atomic::AtomicUsize,
    retained_value_roots: Mutex<HashSet<Value<'a>>>,
    model: &'a core::Model,
    checked: &'a Checked,
    definitions: Vec<Option<&'a DefinitionKind>>,
    library_functions: Vec<Option<Arc<library_functions::Function>>>,
    specs: HashMap<&'a str, SymbolId>,
    step: Option<SymbolId>,
    state_indices: Vec<Option<usize>>,
    record_orders: Vec<Option<Vec<usize>>>,
    record_positions: Vec<Option<Vec<usize>>>,
    constructor_positions: HashMap<(SymbolId, String), HashMap<String, usize>>,
    record_name_orders: HashMap<(SymbolId, String), Vec<String>>,
    generated_symbols: HashMap<&'a str, SymbolId>,
    record_field_indices: Vec<Option<Vec<usize>>>,
    state_validation: eval_cache::WorkerCaches<refinements::StateValidation<'a>>,
    range_metadata: HashMap<(usize, usize), bool>,
    symbol_ranges: Vec<bool>,
    share_state_ranges: Vec<bool>,
    action_relations: eval_cache::WorkerCaches<expression_calls::ActionRelations<'a>>,
    diag_check_stats: bool,
    action_cache: actions::action_cache::Caches<'a>,
    compiled: compiled_eval::Program<'a>,
    no_memo: bool,
    no_check_skip: bool,
    no_singleton_union: bool,
    no_action_buffers: bool,
    action_buffers: eval_cache::WorkerCaches<Vec<action_reuse::Buffers<'a>>>,
    update_buffers: eval_cache::WorkerCaches<Vec<updates::Buffers<'a>>>,
    instance_lists: eval_cache::WorkerCaches<HashSet<Arc<[ActionInstance<'a>]>>>,
    type_memos: eval_cache::WorkerCaches<Vec<HashMap<(usize, Value<'a>), bool>>>,
    invariant_memo: eval_cache::WorkerCaches<invariant_memo::Memo>,
    no_decode_arrays: bool,
    no_case_slots: bool,
    no_operand_fusion: bool,
    no_invariant_memo: bool,
    cache_bounds: cache_bounds::CacheBounds,
    no_guard_lease: bool,
    no_classification_cache: bool,
    no_tuple_membership: bool,
    no_tableau_merge: bool,
    no_tableau_memo: bool,
    no_liveness_search: bool,
    no_dynamic_expansion: bool,
    no_read_owned: bool,
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    diag_time_encode: bool,
    #[cfg(all(feature = "native", not(target_arch = "wasm32")))]
    diag_encode_ns: Option<Arc<AtomicU64>>,
    symbol_names: Vec<&'a str>,
    symbol_spans: Vec<Arc<Span>>,
    action_spans: Vec<Arc<Span>>,
    classifications: successor::Classifications,
    constants: constants::Constants<'a>,
    literal_values: Vec<Option<Value<'a>>>,
    cached_strings: HashMap<&'a str, ArenaString<'a>>,
    scenario_bindings: HashMap<&'a str, scenario_bindings::Bindings<'a>>,
    integer_range: IntegerRangeTracker,
    ranks: PickRanks,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct EvalCacheKey<'a> {
    symbol: SymbolId,
    arguments: Vec<Value<'a>>,
    captures: Vec<(SymbolId, Value<'a>)>,
}

#[derive(Default)]
struct EvalCache<'a> {
    ordering: order::Keys<'a>,
    values: HashMap<EvalCacheKey<'a>, Value<'a>>,
    validations: HashSet<(SymbolId, Value<'a>)>,
    recursion_depth: usize,
    expression_depth: usize,
    measures: Vec<(SymbolId, Option<i64>)>,
    #[cfg(test)]
    body_evaluations: usize,
    #[cfg(test)]
    measure_evaluations: usize,
}

struct SimulationRng(u64);

struct NativeSpill {
    path: PathBuf,
    limit: u64,
    used: u64,
    budget: Option<Arc<crate::budget::Budget>>,
    cleanup_reserved: bool,
    lock: Option<std::fs::File>,
}

struct Graph<'a> {
    arena: &'a ValueArena,
    capture: Option<graph_capture::Capture>,
    initial_count: usize,
    states: StateTable,
    keys: StateTable,
    parents: ParentTable,
    adjacency: Vec<Vec<u32>>,
    fairness_adjacency: Vec<Vec<u32>>,
    edges: Vec<GraphEdge<'a>>,
    labels: Vec<TransitionLabel<'a>>,
    transitions: usize,
    transitions_by_site: SiteCounts,
    structural_failure: Option<usize>,
    deadlock: Option<usize>,
    properties: HashMap<String, usize>,
    stopped_always: HashMap<String, bool>,
    step_properties: HashMap<String, StepWitness<'a>>,
    error: Option<RuntimeError>,
    error_rank: Option<usize>,
    body_fault: std::sync::Mutex<Option<RuntimeError>>,
    incomplete: bool,
    timed_out: bool,
    interrupted: bool,
    configured_memory_stop: Option<String>,
    liveness_cut: bool,
    state_bytes: usize,
    shared_bytes: usize,
    edge_heap_bytes: usize,
    deadline: Option<Instant>,
    liveness_poll: bool,
    atom_workers: usize,
    liveness_deadline: std::sync::OnceLock<Option<crate::budget::DeadlineFlag>>,
    liveness_reserve: bool,
    liveness_product: bool,
    liveness_atoms: Option<liveness::PreparedAtoms<'a>>,
    edge_rows_dropped: bool,
    scenario: String,
    fingerprint_only: bool,
    longest_key: Arc<LongestKey>,
    stopped_job: Option<(String, String)>,
    symmetry: Option<SymmetryGroup>,
    spill: Option<NativeSpill>,
    constraint_counts: BTreeMap<String, u64>,
    prepared_metadata: memory::PreparedMetadata,
    constraint_stopped: HashSet<usize>,
    action_stopped: HashSet<usize>,
    view_witness: Option<trace::ViewWitness>,
}

struct StepWitness<'a> {
    source: usize,
    successor: State<'a>,
    label: u32,
}

#[derive(Clone, Copy)]
struct Parent {
    state: std::num::NonZeroU32,
    label: u32,
}

#[derive(Clone)]
struct GraphEdge<'a> {
    target: u32,
    transition: Option<u32>,
    changes_state: bool,
    changed_variables: Vec<bool>,
    fairness_instances: Vec<ActionInstance<'a>>,
    concrete_successor: Option<EncodedState>,
    permutation: u16,
}

#[derive(Clone, Copy)]
struct ExploreLimit<'a> {
    max_duration: Duration,
    max_states: usize,
    cancelled: &'a AtomicBool,
}

struct Expansion<'a> {
    id: usize,
    successors: Result<Vec<successor::Successor<'a>>, RuntimeError>,
    timed_out: bool,
    failed_constraints: Vec<String>,
    sites: Vec<(bool, u32, u32)>,
}

struct ExpandedLevel<'a> {
    expansions: Vec<Expansion<'a>>,
    site_counts: SiteCounts,
    timed_out: bool,
    memory_exceeded: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EvaluatedConstant {
    pub value: trace::Value,
    pub type_name: String,
}

pub use crate::view::{GraphNode, GraphTransition, StateGraph};

mod arithmetic;
use arithmetic::checked_power;
#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
mod diagnostics;
mod encoding;
mod options;
pub use options::{
    DisabledOptimizations, OptimizeMode, Options, SimulationOptions, edge_data_reason,
    exact_states_reason, seen_mode,
};
mod optimize;
pub use optimize::{optimize_choices, optimize_lines};
mod symmetry;
use symmetry::SymmetryGroup;
mod updates;
use encoding::{LongestKey, fingerprint};
mod action_buffer;
mod action_reuse;
mod actions;
mod collections;
mod integer_range;
mod transitions;
mod value_arena;
#[cfg(test)]
mod value_arena_tests;
mod value_gc;
use value_arena::ValueBuf;
pub use value_arena::{ArenaSlice, ArenaStorage, ArenaString, ValueArena};
mod value_map;
mod value_set;
use value_map::CollectMap;
pub use value_map::ValueMap;
use value_set::CollectSet;
pub use value_set::ValueSet;
mod construction;
mod environment;
use environment::Environment;
mod arguments;
mod cache_bounds;
mod eval_cache;
mod evaluation;
mod invariant_memo;
mod read_value;
use arguments::Arguments;
mod expression_calls;
mod list_builtins;
mod operators;
mod range_checks;
mod refinements;
mod scenario;
mod scratch;
mod simulation;
mod value_types;
use simulation::simulate;
mod checking;
mod level_file;
mod storage;
pub use checking::{check, check_bounded, check_with_assumption_check, check_with_options};
pub(crate) use checking::{
    check_index_names, engine_break_warning, replay_traces, replay_traces_with_named_invariants,
    replay_without_model,
};
use storage::{NO_INDEX, ParentTable, Row, StateTable, direct_io};
mod expansion;
use expansion::with_worker_pool as with_pool;
mod visited;
pub use visited::MAX_VISITED_SHARDS;
use visited::Visited;
mod successor;
#[cfg(test)]
use expansion::expand_level;
mod memory;
mod site_counts;
use memory::{engine_error, estimated_graph_bytes, push_spilled_state, spill_state_tables};
use site_counts::SiteCounts;
mod id_limit;
mod search;
mod search_setup;
use search::explore_graph;
mod graph_read;
use graph_read::{allows_deadlock, graph_state, graph_transition_sites};
mod reporting;
mod view_probe;
use reporting::report_job;
mod trace_values;
pub(super) use trace_values::annotate_changes;
pub(crate) use trace_values::annotate_reconstructed_trace;
pub(super) use trace_values::mapped_state_values;
pub use trace_values::state_changes;
pub use trace_values::trace_value;
use trace_values::{graph_step_trace, read_graph_trace, with_trace};
mod constant_eval;
pub use constant_eval::{At2253, at_message_2253, evaluate_constant};
pub(crate) mod indexed_jobs;
pub use indexed_jobs::name_indexed_jobs;
mod refinement_view;
pub use refinement_view::{
    COUNTS_LIMIT_BYTES as REFINEMENT_COUNTS_LIMIT_BYTES, Clause as RefinementClause,
    FULL_LIMIT_BYTES as REFINEMENT_FULL_LIMIT_BYTES, RefinementView, graph_rows,
    refinement_clauses, refinement_indexed, refinement_view,
};
mod graph_export;
use graph_export::outcome_name;
pub use graph_export::state_graph;
#[cfg(test)]
mod engine_fix_tests;
#[cfg(test)]
mod evaluator_tests;
#[cfg(test)]
mod repeated_work_audit_tests;
#[cfg(test)]
mod repeated_work_tests;
#[cfg(test)]
mod s2_fix_tests;
#[cfg(test)]
mod sum_tests;
#[cfg(test)]
mod symmetry_differential_shapes_tests;
#[cfg(test)]
mod symmetry_differential_tests;
#[cfg(test)]
mod symmetry_tests;
