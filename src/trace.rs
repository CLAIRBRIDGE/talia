use crate::{
    artifact::{Build, Job},
    ast::{Decl, DeclKind, Expr, ExprKind, Outcome, Span, Stmt, StmtKind},
    backend::core,
    check::{Checked, Ty, Type},
    explore,
    memory::JvmBudget,
};

use serde::{
    Serialize,
    ser::{SerializeMap, SerializeStruct},
};

use crate::clock::Instant;
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    io::Read,
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::atomic::{AtomicBool, AtomicU64, Ordering},
    thread,
    time::{Duration, SystemTime, UNIX_EPOCH},
};

pub const JAR_SHA256: &str = "936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88";

#[cfg(test)]
mod tests;

mod apalache;
mod apalache_inductive;
mod apalache_memory;
mod apalache_output;
mod apalache_ranges;
mod assumptions;
mod comparison;
mod decode_trace;
mod decoder;
mod decoder_actions;
mod diagnosis;
#[cfg(not(feature = "native"))]
#[path = "lsp/json.rs"]
mod external_json;
mod fairness_note;
mod files;
mod fingerprint_note;
pub(crate) use fingerprint_note::FingerprintReference;
pub use fingerprint_note::{collision_bound, polyval_blocks, readable_bound};
mod indexed_reach;
mod instance_constraints;
mod interrupt;
mod key_text;
mod liveness;
mod parse_value;
mod process;
mod replay;
mod replay_mark;
mod report_counts;
mod report_details;
mod report_human;
mod report_jobs;
mod report_results;
mod report_style;
mod report_types;
mod report_wire;
mod shared_apalache;
mod shared_tlc;
mod step_form;
mod step_names;
mod step_wire;
mod tlc;
mod tlc_guard;
mod tlc_output;
mod tlc_text;
mod value;
mod view_gate;
mod warnings;

pub use apalache::check_apalache;
pub use apalache::check_apalache_with_memory;
pub use apalache_inductive::APALACHE_INDUCTIVE_REFUSAL;
pub use apalache_inductive::check_apalache_inductive;
pub use apalache_inductive::{APALACHE_INIT_LINE, APALACHE_NEXT_LINE};
#[cfg(test)]
use apalache_memory::apalache_budget_arguments;
pub use apalache_memory::apalache_memory_note;
use apalache_memory::run_apalache_command;
use apalache_output::classify_apalache;
use apalache_output::find_itf_trace;
use assumptions::assumption_dependencies;
pub(crate) use assumptions::fairness_assumptions;
pub(crate) use assumptions::stuttering_is_allowed;
pub(crate) use assumptions::stuttering_without_fairness;
#[cfg(test)]
use assumptions::without_fairness;
pub use comparison::ComparisonJob;
pub use comparison::ComparisonSummary;
pub use comparison::DIFFERS_BY_TLC_VIEW_RULE;
pub use comparison::NATIVE_FINDS_UNSAFE_VIEW;
pub use comparison::SymbolicComparison;
pub use comparison::compare_symbolic_apalache;
pub use comparison::compare_tlc_native;
pub(crate) use decode_trace::DecodedTrace;
#[cfg(test)]
use decode_trace::parse_decoded_trace;
#[cfg(test)]
use decode_trace::parse_trace;
use decode_trace::state_changes;
use decoder::ActionMeta;
use decoder::Decoder;
use decoder_actions::action_shape;
use decoder_actions::collect_writes;
use decoder_actions::invocation_args;
use decoder_actions::literals_match;
use decoder_actions::root_path;
pub use diagnosis::DEADLOCK_NO_FAILURE;
pub use diagnosis::DEADLOCK_NO_WITNESS;
pub use diagnosis::DEADLOCK_NOT_CHECKED;
pub use diagnosis::DEADLOCK_NOT_CHECKED_FAILS;
pub use diagnosis::DEADLOCK_NOT_CHECKED_HOLDS;
pub use diagnosis::DEADLOCK_REACHABLE;
pub use diagnosis::DEPENDENCY_CHECK_STATE_LIMIT;
pub use diagnosis::Diagnosis;
pub use diagnosis::DiagnosisAction;
pub use diagnosis::FairnessDependency;
pub use diagnosis::NO_CHANGE_PATTERN;
pub use diagnosis::SEARCH_STOPPED_REASON;
pub use diagnosis::STEP_CANNOT_TAKE_PATTERN;
pub use diagnosis::STOPPED_NOT_CHECKED_LINE;
pub use diagnosis::STOPPED_NOT_CHECKED_REASON;
pub use diagnosis::TAUTOLOGY_LINE;
pub use diagnosis::TAUTOLOGY_REASON;
pub(crate) const STRUCTURAL_COVERAGE_INCOMPLETE: &str = "runtime-error coverage incomplete for: ";
pub(crate) use diagnosis::dependency_skipped_note;
pub(crate) use diagnosis::fairness_meaning;
use files::TempDir;
pub use files::discover;
pub use files::discover_apalache;
pub use files::verify_jar;
use files::write_additional_modules;
pub use interrupt::prepare_interrupt_handler;
pub(crate) use interrupt::{
    LIVENESS_CUT_STOP, LIVENESS_CUT_TIMEOUT, ReconstructionScope, ReplayScope,
    add_memory_stop_note, close_memory_stop_note, native_stop_error, native_stop_reason,
    spawn_native, stop_reaches_evaluation,
};
pub use interrupt::{
    MEMORY_STOP_REASON, clear_memory_stop, interrupted_by_signal, prepare_fallback_report,
    print_fallback_report, stop_for_memory, stopped_by_memory, take_report_output,
};
pub(crate) use interrupt::{interrupt_name, interrupted};
pub(crate) use liveness::diagnose_liveness;
use parse_value::decode_value;
use parse_value::parse_value;
use parse_value::split_top_level;
use process::CommandResult;
use process::SIGKILL;
use process::run_command;
use process::run_command_configured;
pub(crate) use process::tool_output;
use report_counts::GroupCounts;
use report_counts::counted;
use report_counts::grouped;
use report_details::{push_trace_steps, push_warning_trace};
use report_human::HumanDetails;
use report_human::HumanResult;
use report_jobs::bounded_clause_lines;
use report_jobs::not_selected;
use report_jobs::tlc_clause_lines;
use report_jobs::unavailable_job;
use report_jobs::unavailable_report;
pub use report_jobs::{apalache_text_stop_report, interrupted_jobs};
use report_results::short_file;
use report_style::Paint;
use report_style::visible_width;
pub use report_types::Actual;
pub use report_types::JobReport;
pub use report_types::Report;
pub use report_types::Stopped;
pub use report_types::SymmetryReport;
pub use report_types::TransitionSite;
pub use report_types::TransitionSiteKind;
pub use report_types::Warning;
pub use report_types::WarningKind;
pub(crate) use report_types::native_symmetry_report;
pub(crate) use report_types::symmetry_report;
use report_wire::display_job;
pub use tlc::check;
pub use tlc::check_with_memory;
use tlc::run_tlc_job;
pub use tlc::{
    check_with_execution_options, check_with_memory_and_options, check_with_memory_and_workarounds,
};
pub use view_gate::{
    TLC_LIVENESS_UNDER_VIEW, ViewMark, ViewState, ViewWitness, apply_view_gate, unsafe_view_error,
};

#[derive(Clone, Copy, Debug)]
pub struct TlcExecutionOptions {
    pub workers: usize,
    pub deadline: Option<Instant>,
}

impl Default for TlcExecutionOptions {
    fn default() -> Self {
        Self {
            workers: 1,
            deadline: None,
        }
    }
}
pub use instance_constraints::{
    INSTANCE_CONSTRAINTS_FLAG, add_watch_results, untested_warnings, watch_build, watch_jobs,
};
pub use key_text::{parse_key, split_path, string_literal, translate_path};
pub(crate) use replay::normalized_value;
pub use replay::{replay_changes, replay_changes_with};
pub use replay_mark::{ReplayEnd, ReplayMark, replay_fault_error};
pub use step_form::{ArgumentRole, StepForm};
pub use step_names::{translate_action, translate_change, translate_state_value, translate_step};
use step_wire::{DisplayedJob, TraceWire};
use tlc_output::classify;
use tlc_output::distinct_states;
use tlc_output::expectation_name;
use tlc_output::messages;
use tlc_output::property_initial_state_violation;
pub use value::Action;
pub use value::Argument;
pub use value::Change;
pub use value::Step;
pub use value::StoredStates;
pub use value::Trace;
pub use value::TraceEnd;
pub use value::Value;
use value::translate_value;
pub use value::translate_value_names;
pub(crate) use warnings::{fairness_warnings, unforced_warnings};

#[cfg(test)]
mod cost_tests;

mod decoder_index;
