use clap::ValueEnum;

/// A native optimization that `--disable-opt` can turn off.
#[derive(Clone, Copy, ValueEnum, PartialEq, Eq)]
pub(super) enum Optimization {
    /// Insert a singleton union element without a temporary set.
    SingletonUnion,
    /// Reuse action traversal metadata and invocation argument buffers per worker.
    ActionBuffers,
    /// Decode canonical collection order without sorting it again.
    DecodeArrays,
    /// Bound product reservations and allocate SCC members once.
    LivenessReserve,
    /// Precompute literal matches for large plain liveness automata.
    LivenessProduct,
    /// Resolve case-pattern field positions once during compilation.
    CaseSlots,
    /// Poll a deadline flag (--timeout or --max-millis) instead of the clock during liveness checking.
    LivenessPoll,
    /// Merge compatible eventually-always clauses before tableau construction.
    TableauMerge,
    /// Expand each tableau `next` set once, merge equivalent tableau nodes and drop covered ones.
    TableauMemo,
    /// Retain the selected value directly when resolving a projection.
    ReadOwned,
    /// Share small expansion chunks among existing workers.
    DynamicExpansion,
    /// Search tuple membership without interning a temporary tuple.
    TupleMembership,
    /// Use one hash-table lookup when a visited fingerprint is new.
    VisitedEntry,
    /// Reuse costly guard results when the values they read repeat.
    GuardCache,
    /// Reuse a write's result when the values it reads repeat.
    WriteCache,
    /// Reuse constructor names and string literals without interner locks.
    ConstructorCache,
    /// Buffer spill writes and compare disk keys with parallel positional reads.
    SpillIo,
    /// Skip invariant conjuncts that a step cannot change.
    CheckSkip,
    /// Prepare and check large initial frontiers with native workers.
    ParallelInit,
    /// Stage liveness edges and decoded predecessors for ordered publication.
    ParallelPublish,
    /// Memo cache for definition calls.
    Memo,
    /// Read slot, state-variable and literal operands inside their parent evaluator node.
    OperandFusion,
    /// Keep the values of new frontier states and expand from them without decoding again.
    FrontierValues,
    /// Keep derived values of the last two states, not one, per worker.
    DerivedPair,
    /// Remember invariant conjuncts that passed, by the values they read.
    InvariantMemo,
    /// Keep a per-thread table of recent value slices ahead of the shared interner.
    InternFront,
    /// Share one evaluation cache lease across the guards of an action.
    GuardLease,
    /// Remember recent constraint and view results by state. Symmetry keeps its cache.
    ClassificationCache,
    /// Expand each level in state ID order at two or more workers.
    FrontierOrder,
    /// Keep one set of worker threads across BFS levels.
    WorkerPool,
    /// Size the flat seen tables of fingerprints by doubling (3/4 full), not densely in
    /// small steps (7/8 full): the tables are bigger and copy members less often.
    DenseSeen,
    /// Cache field digests and defer successor encoding in flat fingerprint searches.
    IncrementalStateEncoding,
    /// After a spill, keep the waiting states of the worker search in level files on disk.
    LevelDisk,
    /// Compress native disk level blocks with zstd level 1 when they shrink.
    LevelBlockCompression,
    /// Decide the liveness components in one search, with nested searches for the refinements.
    LivenessSearch,
    /// Write and read the files of a search on disk with direct I/O, not through the page cache.
    DirectIo,
    /// Publish each arrival-order expansion batch before expanding the next.
    BatchPublication,
    /// Encode only the renamings that can give the least symmetry key (the key is the same).
    SymmetryPrune,
    /// After a spill, read the waiting states of the ordered search back from the state file.
    OrderedFrontierDisk,
    /// After a spill, near the memory limit, move the seen set of the worker search to disk.
    SeenDisk,
    /// The field cache of the parts encoder holds a field of any size within a budget of 512 KiB for each worker.
    /// Off: cache fields up to 2,048 bytes and encode a larger field again for every successor.
    WideFieldCache,
    /// Keep the state rows over 15 bytes in 256 KiB mappings of each worker, unmapped when no row
    /// is live, so that a spill gives their memory back. Off: each row is its own heap block.
    RowSlabs,
    /// After a spill, when worker chunks join or the search publishes a batch of states on disk, give the
    /// allocator's free pages back to the system (Linux glibc). This happens only when resident
    /// memory is a step over the estimate and grew by a step since the last trim. A step is the
    /// larger of 64 MiB and 1/16 of the memory limit. Off: no trim at a join.
    JoinTrim,
    /// With `--memory-limit` under 512 MiB, cap the glibc malloc arenas at the limit divided by
    /// 256 MiB, at least 1 (Linux glibc), so that free memory is not stranded in many arenas.
    /// Off: the default arenas, which are faster and can hold much free memory resident.
    ArenaCap,
    /// With `--engine-log`, the `level` event splits `workers x expand_ms` into the phases of the workers (the successors,
    /// the claims, the publication, the checks, the park at the join): each worker reads a clock about 5 times for each
    /// transition. Off: no worker reads a clock, and the `level` event has none of the `worker_*` fields.
    /// The timers can slow the search when logging is on. They do no work when logging is off.
    WorkerTimers,
    /// With `--memory-limit`, use one glibc malloc arena per worker plus four.
    /// Off: use one arena below 512 MiB. At 512 MiB or higher, use half the worker count rounded down,
    /// plus one, with a minimum of two. Only the number of arenas changes: glibc thresholds have their own switch
    /// (`malloc-thresholds`), and `arena-cap` turns off the whole cap. Linux glibc only. Speed and memory only.
    ArenaPerWorker,
    /// With `--memory-limit`, set the glibc trim threshold (limit / 64 MiB, 1 to 8 MiB, under 512 MiB; 1 MiB from
    /// 512 MiB) and, under 512 MiB, the mmap threshold (256 KiB). Off: the glibc defaults for both. Only the
    /// thresholds: the number of arenas has its own switch (`arena-per-worker`), and `arena-cap` turns off the
    /// whole cap. Linux glibc only. Speed and memory only.
    MallocThresholds,
    /// The memory watch trims the allocator's free pages when glibc free memory is over half of
    /// the unused-memory ceiling, min(limit / 10, 256 MiB) / 2 (30 MiB at a limit of 600 MiB), at
    /// most once in 200 ms (Linux glibc). Off: only the trims at the joins; free memory that
    /// builds inside a chunk stays resident until the next join.
    TrimWatch,
    /// Cap the exact recent-state table at a sixteenth of the memory limit. Off: use its size
    /// at the move. A smaller cap saves memory but can write and read more seen files.
    RecentBudget,
    /// Retain recently seen run members in the recent table.
    RecentCache,
    /// Suppress duplicate candidates while their wait is live.
    CandidateDedupe,
    /// Keep ordered admission even when `--seen-filter-direct` was given. The filter stays on.
    SeenFilterDirect,
    /// `--deterministic` and `--tlc-parity`: number the states in discovery order with files from
    /// level 0 (one confirm pass for each level) instead of in memory until the budget asks.
    RamLevels,
    /// A run that checks liveness gives each edge the ID of its target at once, from the seen table in
    /// memory, and writes the edge one time (the double ID). Off: the edges go through the spool and
    /// the sorted resolve at each level end, with the state tables in files (less resident memory, more
    /// time). `--disable-opt ram-levels` and a view witness search use the sorted resolve in either
    /// case. The report says which route a run took (`optimize`, `edge targets`).
    /// Speed and memory only.
    EdgeIdsAtOnce,
    /// `--deterministic` and `--tlc-parity` in exact mode (and with liveness) give each new state its ID at its
    /// claim and number each level in discovery order at its join: the numbers of the order in which one thread
    /// finds the states, in memory, on all workers. Off: the sorted protocol (one numbering thread for narrow
    /// levels, a confirm pass on files for wide ones). The numbers, the traces and the report are the same on
    /// both sides; speed and memory only. A run with `--stop-at-first`, `--max-states` or `--max-millis` takes this
    /// numbering too (the report says which route a run took: `optimize`).
    DeterministicAtOnce,
    /// Do not bound the threads of the confirm pass of the seen set on disk by the soft limit of open files
    /// (each deciding thread holds one descriptor for each run of its partition). Off: as many threads as
    /// workers, which fails with "Too many open files" under a limit of 256 (macOS by default). With the
    /// bound a low limit gives fewer deciding threads and the same result.
    NofileBudget,
    /// Do not move the seen set to disk when resident memory plus the growth that a chunk added between the
    /// last two joins would pass the limit before the next join (the spare region). Off: only the estimate and
    /// the resident rule (the eviction ratio) start the move, and a run whose chunks grow by more than the room
    /// that is left can stop at the memory limit between two joins. Results do not change.
    SpareMove,
    /// A run that keeps edges with fingerprint keys (`--graph`, `--graph-dir`): the move rules count the
    /// table of state IDs that the move of the seen set builds (24 bytes for each stored state), so the
    /// move starts while the table fits. Off: the move rules do not count it; a run near its limit can end
    /// at the hard stop during the move, and a run with room can stay in memory and be faster. Results do
    /// not change.
    EntryIdCharge,
    /// A default-budget run (no `--memory-limit`) tests the temporary reservation of a seen sweep
    /// against the run's stop (90% of RAM), not against the budget. Off: test against the budget; then
    /// a sweep whose estimate has passed the budget between two joins, or an exact-mode sweep whose
    /// reservation does not fit under it, stops the run with "the seen sweep temporary reservation
    /// ... is over the limit".
    SweepCeiling,
    /// Keep the state budget of a chunk of work in memory always on. Off: the budget applies only when resident
    /// memory plus the room above the eviction threshold is over the eviction point, so a run far under its limit keeps
    /// chunks of full size (and `--eviction-threshold` no longer changes its speed). Results do not change.
    RamBudgetGate,
    /// Liveness: keep the last block of the edge log only, not a bounded set of parsed blocks. Off: the cycle search reads,
    /// checks and parses a block again at most lookups. Speed and memory only; results do not change.
    EdgeLogCache,
    /// TLA+: a closed expression becomes one definition that TLC evaluates once.
    TlaConstantHoist,
    /// TLA+: a type check written as a predicate becomes one `\\in` of a set.
    TlaMembership,
    /// TLA+: a value repeated under a quantifier gets one `LET` in the quantifier's body.
    TlaLetShare,
    /// TLA+: simplify expressions before emitting them.
    TlaSimplify,
    /// TLA+: omit a range check on a value or write when Talia proves that it cannot fail.
    /// Off: keep those checks, which may slow TLC. Use this if you suspect a range-proof problem.
    TlaRangeProof,
    /// TLA+: replace eligible calls with the function body. Off: keep the calls.
    /// This can change the size of the emitted text and TLC's speed. Use this if you suspect an inlining problem.
    TlaInlineArgs,
    /// TLA+ import: translate FiniteSetsExt Max and Min to native Talia forms.
    TlaCommunityTable,
    /// TLA+ import: for an eligible CHOOSE function, compute values once for keys with a
    /// witness. For other keys, call the function.
    TlaChoosePoints,
}

impl Optimization {
    pub(super) fn is_import(&self) -> bool {
        matches!(self, Self::TlaCommunityTable | Self::TlaChoosePoints)
    }

    pub(super) fn is_tla(&self) -> bool {
        matches!(
            self,
            Self::TlaConstantHoist
                | Self::TlaMembership
                | Self::TlaLetShare
                | Self::TlaSimplify
                | Self::TlaRangeProof
                | Self::TlaInlineArgs
        )
    }
}

pub(super) fn check_disable_opt(names: &[Optimization], engine: &str) -> Result<(), String> {
    let names: Vec<Optimization> = names
        .iter()
        .copied()
        .filter(|name| !name.is_import())
        .collect();
    if names.iter().any(|name| !name.is_tla()) && !matches!(engine, "native" | "parity") {
        return Err("this --disable-opt name applies only to --engine native or parity".into());
    }
    if names.iter().any(Optimization::is_tla) && !matches!(engine, "tlc" | "parity") {
        return Err(
            "a --disable-opt name that starts with tla applies only to --engine tlc or parity"
                .into(),
        );
    }
    Ok(())
}

pub(super) fn tla_passes(
    names: &[Optimization],
    facts: talia::backend::EmitterFacts,
) -> talia::backend::TlaPasses {
    let base = talia::backend::TlaPasses::for_mode(facts);
    talia::backend::TlaPasses {
        constant_hoist: base.constant_hoist && !names.contains(&Optimization::TlaConstantHoist),
        membership: base.membership && !names.contains(&Optimization::TlaMembership),
        let_share: base.let_share && !names.contains(&Optimization::TlaLetShare),
        simplify: base.simplify && !names.contains(&Optimization::TlaSimplify),
        range_proof: base.range_proof && !names.contains(&Optimization::TlaRangeProof),
        inline_state_args: base.inline_state_args && !names.contains(&Optimization::TlaInlineArgs),
        ..base
    }
}

#[derive(clap::Args, Clone, Copy)]
pub(super) struct FactsArgs {
    /// The TLA+ text evaluates each value where Talia evaluates it: an argument that the
    /// body may not read is evaluated at the call, and a map or a filter whose entries can
    /// fail is built where it is made, so TLC reports such a failure as native and Z3 do.
    /// Off by default: the text follows TLC, which evaluates a value only where the model
    /// reads it, and the TLC report warns at each value that can fail. `--engine parity`
    /// always runs TLC on this text, so that both engines check the same meaning.
    #[arg(long)]
    pub(super) strict_tla: bool,
    /// Advanced: how the TLA+ text treats a check that a proof removes. `facts` puts each
    /// one back as an internal check and states the facts that the proofs use; a failure
    /// names the rule. `no-proofs` keeps every check. `off` is the default text.
    #[arg(long, value_enum, value_name = "MODE")]
    pub(super) emitter_facts: Option<FactsMode>,
}

impl FactsArgs {
    pub(super) fn mode(&self) -> talia::backend::EmitterFacts {
        match self.emitter_facts {
            None | Some(FactsMode::Off) => talia::backend::EmitterFacts::Off,
            Some(FactsMode::Facts) => talia::backend::EmitterFacts::Facts,
            Some(FactsMode::NoProofs) => talia::backend::EmitterFacts::NoProofs,
        }
    }
}

#[derive(Clone, Copy, clap::ValueEnum)]
pub(super) enum FactsMode {
    Off,
    Facts,
    NoProofs,
}

/// `talia compile`: the mode, and the Apalache text for the inductive check of the facts.
#[derive(clap::Args, Clone, Copy)]
pub(super) struct CompileFacts {
    #[command(flatten)]
    pub(super) facts: FactsArgs,
    /// Internal tooling: write the Apalache text for checking emitter facts.
    #[arg(long, hide = true)]
    pub(super) apalache: bool,
}

pub(super) fn disabled_optimizations(
    names: &[Optimization],
) -> talia::explore::DisabledOptimizations {
    talia::explore::DisabledOptimizations {
        singleton_union: names.contains(&Optimization::SingletonUnion),
        action_buffers: names.contains(&Optimization::ActionBuffers),
        decode_arrays: names.contains(&Optimization::DecodeArrays),
        liveness_reserve: names.contains(&Optimization::LivenessReserve),
        liveness_product: names.contains(&Optimization::LivenessProduct),
        case_slots: names.contains(&Optimization::CaseSlots),
        liveness_poll: names.contains(&Optimization::LivenessPoll),
        tableau_merge: names.contains(&Optimization::TableauMerge),
        tableau_memo: names.contains(&Optimization::TableauMemo),
        read_owned: names.contains(&Optimization::ReadOwned),
        dynamic_expansion: names.contains(&Optimization::DynamicExpansion),
        visited_entry: names.contains(&Optimization::VisitedEntry),
        tuple_membership: names.contains(&Optimization::TupleMembership),
        write_cache: names.contains(&Optimization::WriteCache),
        guard_cache: names.contains(&Optimization::GuardCache),
        constructor_cache: names.contains(&Optimization::ConstructorCache),
        spill_io: names.contains(&Optimization::SpillIo),
        check_skip: names.contains(&Optimization::CheckSkip),
        parallel_init: names.contains(&Optimization::ParallelInit),
        parallel_publish: names.contains(&Optimization::ParallelPublish),
        memo: names.contains(&Optimization::Memo),
        operand_fusion: names.contains(&Optimization::OperandFusion),
        frontier_values: names.contains(&Optimization::FrontierValues),
        derived_pair: names.contains(&Optimization::DerivedPair),
        invariant_memo: names.contains(&Optimization::InvariantMemo),
        intern_front: names.contains(&Optimization::InternFront),
        guard_lease: names.contains(&Optimization::GuardLease),
        classification_cache: names.contains(&Optimization::ClassificationCache),
        frontier_order: names.contains(&Optimization::FrontierOrder),
        worker_pool: names.contains(&Optimization::WorkerPool),
        dense_seen: names.contains(&Optimization::DenseSeen),
        incremental_state_encoding: names.contains(&Optimization::IncrementalStateEncoding),
        level_disk: names.contains(&Optimization::LevelDisk),
        level_block_compression: names.contains(&Optimization::LevelBlockCompression),
        liveness_search: names.contains(&Optimization::LivenessSearch),
        direct_io: names.contains(&Optimization::DirectIo),
        batch_publication: names.contains(&Optimization::BatchPublication),
        symmetry_prune: names.contains(&Optimization::SymmetryPrune),
        ordered_frontier_disk: names.contains(&Optimization::OrderedFrontierDisk),
        seen_disk: names.contains(&Optimization::SeenDisk),
        wide_field_cache: names.contains(&Optimization::WideFieldCache),
        row_slabs: names.contains(&Optimization::RowSlabs),
        join_trim: names.contains(&Optimization::JoinTrim),
        arena_cap: names.contains(&Optimization::ArenaCap),
        worker_timers: names.contains(&Optimization::WorkerTimers),
        arena_per_worker: names.contains(&Optimization::ArenaPerWorker),
        malloc_thresholds: names.contains(&Optimization::MallocThresholds),
        trim_watch: names.contains(&Optimization::TrimWatch),
        recent_budget: names.contains(&Optimization::RecentBudget),
        recent_cache: names.contains(&Optimization::RecentCache),
        candidate_dedupe: names.contains(&Optimization::CandidateDedupe),
        seen_filter_direct: names.contains(&Optimization::SeenFilterDirect),
        ram_levels: names.contains(&Optimization::RamLevels),
        edge_ids_at_once: names.contains(&Optimization::EdgeIdsAtOnce),
        deterministic_at_once: names.contains(&Optimization::DeterministicAtOnce),
        nofile_budget: names.contains(&Optimization::NofileBudget),
        spare_move: names.contains(&Optimization::SpareMove),
        entry_id_charge: names.contains(&Optimization::EntryIdCharge),
        sweep_ceiling: names.contains(&Optimization::SweepCeiling),
        ram_budget_gate: names.contains(&Optimization::RamBudgetGate),
        edge_log_cache: names.contains(&Optimization::EdgeLogCache),
    }
}
