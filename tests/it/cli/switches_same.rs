use serde_json::Value;
use std::collections::BTreeSet;
use std::process::Command;
use talia::{backend, check, modules};

#[cfg(feature = "test-hooks")]
mod batch_publication;
mod constraint_count;
mod corpus;
mod deterministic_each;
mod edge_log_cache;
mod emit_compare;
mod emitter;
#[cfg(feature = "test-hooks")]
mod fingerprint;
mod importer;
mod initial_limit;
mod liveness_search;
mod replay_comparison;
#[cfg(feature = "test-hooks")]
mod row_slabs;
#[cfg(feature = "test-hooks")]
mod spill;
mod symmetry;
mod tool_tlc;
mod view_routes;

use emit_compare::{Emitted, emit, emitter_differences};
use replay_comparison::without_lasso;

const NATIVE: &[&str] = &[
    "singleton-union",
    "action-buffers",
    "decode-arrays",
    "liveness-reserve",
    "liveness-product",
    "case-slots",
    "liveness-poll",
    "tableau-merge",
    "tableau-memo",
    "read-owned",
    "dynamic-expansion",
    "tuple-membership",
    "visited-entry",
    "guard-cache",
    "write-cache",
    "constructor-cache",
    "spill-io",
    "check-skip",
    "parallel-init",
    "parallel-publish",
    "memo",
    "operand-fusion",
    "frontier-values",
    "derived-pair",
    "invariant-memo",
    "intern-front",
    "guard-lease",
    "classification-cache",
    "frontier-order",
    "worker-pool",
    "dense-seen",
    "incremental-state-encoding",
    "level-disk",
    "level-block-compression",
    "liveness-search",
    "direct-io",
    "batch-publication",
    "symmetry-prune",
    "ordered-frontier-disk",
    "seen-disk",
    "wide-field-cache",
    "row-slabs",
    "ram-levels",
    "edge-ids-at-once",
    "deterministic-at-once",
    "nofile-budget",
    "spare-move",
    "entry-id-charge",
    "sweep-ceiling",
    "ram-budget-gate",
    "edge-log-cache",
    "join-trim",
    "arena-cap",
    "worker-timers",
    "arena-per-worker",
    "malloc-thresholds",
    "trim-watch",
    "recent-budget",
    "recent-cache",
    "candidate-dedupe",
    "seen-filter-direct",
];

const PARALLEL: &[&str] = &[
    "dynamic-expansion",
    "frontier-order",
    "parallel-init",
    "parallel-publish",
    "worker-pool",
];

const EMITTER: &[&str] = &[
    "tla-constant-hoist",
    "tla-membership",
    "tla-let-share",
    "tla-simplify",
    "tla-range-proof",
    "tla-inline-args",
];

const EVERY_SWITCH_MODELS: &[&str] = &[
    "examples/public/ports/DieHard/model.tal",
    "tests/fixtures/meaning/fnrange_guard.tal",
];

const LIVENESS: &[&str] = &[
    "liveness-reserve",
    "liveness-product",
    "liveness-poll",
    "tableau-merge",
    "tableau-memo",
    "liveness-search",
    "batch-publication",
    "ordered-frontier-disk",
    "edge-log-cache",
];

const LIVENESS_MODELS: &[&str] = &[
    "tests/fixtures/liveness/ring.tal",
    "tests/fixtures/symmetry/temporal-fairness.tal",
    "tests/fixtures/liveness/fair-constraint-boundary.tal",
];

const EVALUATION: &[&str] = &[
    "action-buffers",
    "case-slots",
    "check-skip",
    "classification-cache",
    "constructor-cache",
    "decode-arrays",
    "derived-pair",
    "frontier-values",
    "guard-cache",
    "guard-lease",
    "intern-front",
    "invariant-memo",
    "memo",
    "operand-fusion",
    "read-owned",
    "singleton-union",
    "tuple-membership",
    "visited-entry",
    "write-cache",
];

const EVALUATION_MODELS: &[&str] = &[
    "tests/fixtures/constraints/view.tal",
    "tests/fixtures/repeated-work/parameterized-guard.tal",
    "tests/fixtures/repeated-work/type-ok.tal",
    "tests/fixtures/meaning/deadlock_real.tal",
    "tests/fixtures/symmetry/multi-orbit.tal",
];

const PARALLEL_MODELS: &[&str] = &[
    "tests/fixtures/search-dedupe/ring.tal",
    "tests/fixtures/search-dedupe/layers.tal",
    "tests/fixtures/liveness/ring.tal",
];

const SPILL_MODEL: &str = "tests/fixtures/observe/engine_log_spill.tal";

const EMITTER_MODELS: &[&str] = &[
    "tests/fixtures/instances/indexed_module_types.tal",
    "tests/fixtures/emitter-facts/strict-args/derived_name.tal",
    "tests/fixtures/emitter-facts/strict-args/unread_record_field.tal",
    "tests/fixtures/emitter-facts/range-force/absent_key_argument.tal",
    "tests/fixtures/emitter-facts/range-force/unread_failing_argument.tal",
    "tests/fixtures/emitter-facts/lazy-values/fn_result_map.tal",
    "tests/fixtures/repeated-work/type-ok.tal",
    "tests/fixtures/repeated-work/quantifier-let.tal",
    "tests/fixtures/emitter-facts/membership/field_before_tag.tal",
    "tests/fixtures/emitter-facts/calls/function_two_calls.tal",
    "tests/fixtures/process-ports/aba-asyn-byz/model.tal",
    "tests/fixtures/libraries/relation-engine-agreement.tal",
    "examples/public/ports/ewd840/model.tal",
    "examples/public/ports/Paxos/model.tal",
];

fn run(model: &str, arguments: &[&str]) -> (Option<i32>, Value) {
    run_with(model, arguments, &[])
}

fn run_with(model: &str, arguments: &[&str], settings: &[(&str, &str)]) -> (Option<i32>, Value) {
    let (code, report, _) = run_output(model, arguments, settings);
    (code, report)
}

fn run_output(
    model: &str,
    arguments: &[&str],
    settings: &[(&str, &str)],
) -> (Option<i32>, Value, String) {
    let cache = std::env::temp_dir().join(format!("talia-switches-same-{}", std::process::id()));
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", model, "--json", "--timeout", "120"])
        .args(crate::support::tla_flag(model))
        .args(arguments)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env("XDG_CACHE_HOME", cache)
        .env_remove("TALIA_TEST_EXPANSION_BATCH_SOURCES")
        .env_remove("TALIA_NATIVE_DIAG")
        .env_remove(spill::SPILL_AT.0)
        .envs(settings.iter().copied())
        .output()
        .unwrap();
    crate::support::remove_kept_import(&output.stderr);
    let report = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{model} {arguments:?}: {error}: {}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    (output.status.code(), report, stderr)
}

fn results(code: Option<i32>, report: &Value, exact: bool) -> Value {
    let jobs = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| {
            let mut job = job.clone();
            let object = job.as_object_mut().unwrap();
            if let Some(incomplete) = object.get_mut("incomplete")
                && let Some(incomplete) = incomplete.as_object_mut()
            {
                incomplete.remove("elapsed_ms");
            }
            if !exact {
                let absent = |key: &str| object.get(key).is_none_or(Value::is_null);
                let complete = absent("trace") && absent("incomplete");
                replay_comparison::parallel_coverage(object);
                object.retain(|key, _| {
                    matches!(
                        key.as_str(),
                        "property"
                            | "scenario"
                            | "spec"
                            | "actual"
                            | "matched"
                            | "replay"
                            | "index_results"
                    ) || (complete && key == "states")
                });
            }
            job
        })
        .collect::<Vec<_>>();
    let mut warnings = report["warnings"].clone();
    if let Some(warnings) = warnings.as_array_mut() {
        for warning in warnings {
            if warning["kind"] == "fingerprint_collision" {
                *warning =
                    serde_json::json!({ "kind": warning["kind"], "source": warning["source"] });
            }
        }
    }
    serde_json::json!({ "exit": code, "jobs": jobs, "warnings": warnings })
}

fn answers(code: Option<i32>, report: &Value) -> Value {
    let mut answers = results(code, report, false);
    let jobs = report["jobs"].as_array().unwrap();
    for (answer, job) in answers["jobs"].as_array_mut().unwrap().iter_mut().zip(jobs) {
        let absent = |key: &str| job.get(key).is_none_or(Value::is_null);
        if absent("trace") && absent("incomplete") {
            answer["transitions"] = job["transitions"].clone();
        }
    }
    if let Some(warnings) = answers["warnings"].as_array_mut() {
        warnings.retain(|warning| warning["kind"] != "fingerprint_collision");
    }
    answers
}

fn answer_differences(models: &[&str], switches: &[&str], arguments: &[&str]) -> Vec<String> {
    differences_with(models, switches, arguments, answers)
}

fn differences(models: &[&str], switches: &[&str], arguments: &[&str], exact: bool) -> Vec<String> {
    differences_with(models, switches, arguments, |code, report| {
        results(code, report, exact)
    })
}

fn differences_with(
    models: &[&str],
    switches: &[&str],
    arguments: &[&str],
    compare: impl Fn(Option<i32>, &Value) -> Value + Sync,
) -> Vec<String> {
    let pairs = models
        .iter()
        .flat_map(|model| switches.iter().map(move |switch| (*model, *switch)))
        .collect::<Vec<_>>();
    let defaults = parallel(models, |model| {
        let (code, report) = run(model, arguments);
        compare(code, &report)
    });
    let runs = parallel(&pairs, |(model, switch)| {
        let mut with = arguments.to_vec();
        with.extend(["--disable-opt", switch]);
        let (code, report) = run(model, &with);
        compare(code, &report)
    });
    pairs
        .iter()
        .zip(runs)
        .filter_map(|((model, switch), result)| {
            let index = models.iter().position(|each| each == model).unwrap();
            let same = if LASSO.contains(switch) {
                without_lasso(&result) == without_lasso(&defaults[index])
            } else {
                result == defaults[index]
            };
            (!same).then(|| {
                format!(
                    "{model} --disable-opt {switch} {arguments:?}:\n  default {}\n  switch  {result}",
                    defaults[index]
                )
            })
        })
        .collect()
}

const LASSO: &[&str] = &["tableau-merge", "tableau-memo", "liveness-search"];

fn parallel<T: Sync, R: Send>(items: &[T], work: impl Fn(&T) -> R + Sync) -> Vec<R> {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut out = std::thread::scope(|scope| {
        let handles = (0..4)
            .map(|_| {
                let worker = || {
                    let mut done = vec![];
                    loop {
                        let index = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some(item) = items.get(index) else {
                            break done;
                        };
                        done.push((index, work(item)));
                    }
                };
                std::thread::Builder::new()
                    .stack_size(64 << 20)
                    .spawn_scoped(scope, worker)
                    .unwrap()
            })
            .collect::<Vec<_>>();
        handles
            .into_iter()
            .flat_map(|handle| handle.join().unwrap())
            .collect::<Vec<_>>()
    });
    out.sort_by_key(|(index, _)| *index);
    out.into_iter().map(|(_, result)| result).collect()
}

#[test]
fn the_lists_name_every_switch() {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "tests/fixtures/derived.tal",
            "--disable-opt",
            "no-such-switch",
        ])
        .output()
        .unwrap();
    let error = String::from_utf8_lossy(&output.stderr);
    let start = error.find("[possible values: ").unwrap() + "[possible values: ".len();
    let values = &error[start..];
    let named = values[..values.find(']').unwrap()]
        .split(',')
        .map(|name| name.trim().to_string())
        .collect::<BTreeSet<_>>();
    let listed = NATIVE
        .iter()
        .chain(EMITTER)
        .chain(importer::IMPORTER)
        .map(|name| name.to_string())
        .collect::<BTreeSet<_>>();
    assert_eq!(named, listed);
    assert!(PARALLEL.iter().all(|name| NATIVE.contains(name)));
}

#[test]
fn a_native_switch_changes_no_result_at_one_worker() {
    let arguments = ["--engine", "native", "--workers", "1"];
    let mut wrong = differences(EVERY_SWITCH_MODELS, NATIVE, &arguments, true);
    wrong.extend(differences(LIVENESS_MODELS, LIVENESS, &arguments, true));
    wrong.extend(differences(EVALUATION_MODELS, EVALUATION, &arguments, true));
    let exact = ["--engine", "native", "--workers", "1", "--exact"];
    let exact_only = ["visited-entry", "spill-io"];
    wrong.extend(differences(EVERY_SWITCH_MODELS, &exact_only, &exact, true));
    wrong.extend(differences(
        EVALUATION_MODELS,
        &exact_only[..1],
        &exact,
        true,
    ));
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_parallel_switch_changes_no_verdict_at_two_workers() {
    let arguments = [
        "--engine",
        "native",
        "--workers",
        "2",
        "--memory-limit",
        "2048",
    ];
    let wrong = differences(PARALLEL_MODELS, PARALLEL, &arguments, false);
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn the_spill_switch_changes_no_result() {
    let folder = spill::folder("spill");
    let run = |name: &str, switch: &[&str]| {
        let log = folder.join(format!("{name}.jsonl"));
        let log_name = log.to_string_lossy().into_owned();
        let mut arguments = vec!["--engine", "native", "--workers", "1", "--exact"];
        arguments.extend(["--memory-limit", "64", "--engine-log", log_name.as_str()]);
        arguments.extend(switch);
        let (code, report) = run_with(SPILL_MODEL, &arguments, &[spill::SPILL_AT]);
        spill::assert_spilled(&log, name);
        results(code, &report, true)
    };
    let default = run("default", &[]);
    let switch = run("spill-io", &["--disable-opt", "spill-io"]);
    let _ = std::fs::remove_dir_all(&folder);
    assert_eq!(
        switch, default,
        "{SPILL_MODEL} --disable-opt spill-io changes a result"
    );
}
