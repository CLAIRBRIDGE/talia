#[expect(
    clippy::module_inception,
    reason = "Keep existing integration test names usable as filters"
)]
mod apalache;
mod apalache_power_sharing;
mod engines;
mod engines_coverage;
mod engines_dyadic;
mod engines_names;
mod engines_ranges;
mod engines_reads;
mod engines_recursion;
mod engines_recursive_records;
mod engines_set_keys;
mod engines_short_circuit;
mod engines_stop_match;
mod engines_temporal_reads;
mod engines_tlc_initial;
mod engines_tuples;
mod engines_update_ranges;
mod engines_variants;
mod fixed_keys;
mod guarded_updates;
mod text_stop;
