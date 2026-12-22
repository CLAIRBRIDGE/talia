mod action_tests;
mod alone_check;
mod bound_names;
mod constraint_check;
mod constraint_engines;
mod fair_index;
mod fair_matrix;
mod fair_paths;
mod formula_reads;
mod fourth_audit;
mod frame_names;
mod git_dependencies;
mod indexed_forms;
mod indexed_texts;
mod instance_assumes;
mod instance_jobs;
mod instance_params;
mod instances;
mod loaded_fair;
mod loaded_files;
mod loaded_reads;
mod local_texts;
mod mapped_alone;
mod mapped_assert;
mod mapped_assert_jobs;
mod mapped_enabled;
mod mapped_enabled_index;
mod mapped_reads;
mod module_scope;
#[expect(
    clippy::module_inception,
    reason = "Keep existing integration test names usable as filters"
)]
mod modules;
mod modules_cli;
mod modules_snapshot;
mod nested_instance_faults;
mod path_indices;
mod refinement_jobs;
mod refinement_warning;
mod sign_places;
mod star_names;
mod temporal_reads;

mod correctness;
