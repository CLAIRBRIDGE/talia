#[cfg(feature = "test-hooks")]
mod atoms_parallel;
mod batch_publication_model;
mod deadlock_marker;
mod deep_expressions;
mod diagnosis_hints;
mod edge_at_once_model;
mod edge_by_fingerprint_model;
mod edge_facts_model;
mod edge_target_model;
#[cfg(feature = "test-hooks")]
mod engine_log;
mod explore;
mod growth_suite;
#[cfg(feature = "test-hooks")]
mod id_limit;
mod init_lifecycle_model;
#[cfg(feature = "test-hooks")]
mod level_disk;
#[cfg(feature = "phase-trace")]
#[cfg(feature = "test-hooks")]
mod phase_timeline;
mod renumber_cut_model;
mod renumber_model;
mod simulate_assert;
mod sorted_stop_model;

#[cfg(feature = "test-hooks")]
fn level_compression_disabled_for_fixture() -> bool {
    match std::env::var("TALIA_TEST_LEVEL_COMPRESSION_ARM").as_deref() {
        Ok("off") => true,
        Ok("on") | Err(std::env::VarError::NotPresent) => false,
        arm => panic!("unexpected level compression arm: {arm:?}"),
    }
}

#[cfg(feature = "test-hooks")]
fn incremental_encoding_disabled_for_fixture() -> bool {
    match std::env::var("TALIA_TEST_STORAGE_ENCODING_ARM").as_deref() {
        Ok("off") => true,
        Err(std::env::VarError::NotPresent) => false,
        arm => panic!("invalid storage encoding arm: {arm:?}"),
    }
}

#[cfg(feature = "test-hooks")]
fn incremental_encoding_args(args: &[&str]) -> &'static [&'static str] {
    if incremental_encoding_disabled_for_fixture() && !args.contains(&"--exact") {
        &["--disable-opt", "incremental-state-encoding"]
    } else {
        &[]
    }
}
mod eviction_threshold;
mod liveness;
mod memory_charge_pin;
#[cfg(feature = "test-hooks")]
mod memory_safety;
mod memory_stop_ledger;
mod native_liveness_soundness;
mod native_parity;
#[cfg(feature = "test-hooks")]
mod nofile_hard_limit;
#[cfg(feature = "test-hooks")]
mod nofile_limit;
mod permit_worker_model;
mod refinement_fairness;
mod repeated_work_runtime;
#[cfg(feature = "test-hooks")]
mod search_dedupe;
#[cfg(feature = "test-hooks")]
mod seen_disk;
mod spec_clauses;
#[cfg(feature = "test-hooks")]
mod spill_left;
mod symmetry;
#[cfg(feature = "test-hooks")]
mod value_gc_fairness;
mod view_safety;
#[cfg(feature = "test-hooks")]
mod view_seen_disk;
#[cfg(feature = "test-hooks")]
mod worker_panic;
