use crate::support;

use std::{fs, process::Command};
use talia::{backend, check, explore, parser, trace::Actual};

fn compile_sources(sources: &[(&str, &str)]) -> (check::Checked, backend::Compilation) {
    let mut declarations = Vec::new();
    for (name, source) in sources {
        declarations.extend(parser::parse(name, source).unwrap());
    }
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

fn check_files(paths: &[&str]) -> Vec<talia::trace::JobReport> {
    check_files_with_workers(paths, 1, false)
}

fn check_files_with_workers(
    paths: &[&str],
    workers: usize,
    deterministic: bool,
) -> Vec<talia::trace::JobReport> {
    let sources = paths
        .iter()
        .map(|path| (*path, fs::read_to_string(path).unwrap()))
        .collect::<Vec<_>>();
    let borrowed = sources
        .iter()
        .map(|(path, source)| (*path, source.as_str()))
        .collect::<Vec<_>>();
    let (checked, compilation) = compile_sources(&borrowed);
    explore::check_with_options(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        &explore::Options {
            workers,
            deterministic,
            ..Default::default()
        },
        true,
    )
    .jobs
}

#[test]
fn liveness_counts_outcomes_and_traces_match_across_worker_counts() {
    let cases: &[&[&str]] = &[
        &[
            "examples/public/drafts/simple.tal",
            "examples/public/drafts/simple-execution.tal",
        ],
        &["tests/fixtures/contracts/fairness_scope.tal"],
        &["tests/fixtures/contracts/spec_clauses.tal"],
        &["tests/fixtures/contracts/strong_fairness.tal"],
        &["tests/fixtures/contracts/env_fairness.tal"],
        &["tests/fixtures/contracts/temporal_equality.tal"],
    ];
    for paths in cases {
        let single = check_files_with_workers(paths, 1, true);
        for workers in [4, 8] {
            let parallel = check_files_with_workers(paths, workers, true);
            assert_eq!(single.len(), parallel.len(), "{}", paths.join(" + "));
            for (left, right) in single.iter().zip(parallel) {
                assert_eq!(left.actual, right.actual, "{}", left.property);
                assert_eq!(left.states, right.states, "{}", left.property);
                assert_eq!(left.transitions, right.transitions, "{}", left.property);
                assert_eq!(left.trace, right.trace, "{}", left.property);
            }
        }
    }
}

fn temporal<'a>(
    jobs: &'a [talia::trace::JobReport],
    property: &str,
    scenario: &str,
) -> &'a talia::trace::JobReport {
    jobs.iter()
        .find(|job| job.property == property && job.scenario == scenario)
        .unwrap()
}

#[test]
fn simple_stutters_without_fairness_and_holds_with_worker_progress() {
    let unfair = check_files(&[
        "examples/public/drafts/simple.tal",
        "examples/public/drafts/simple-execution.tal",
    ]);
    assert_eq!(
        temporal(&unfair, "everyone_eventually_finishes", "two_workers").actual,
        Actual::Counterexample
    );
    let fair = check_files(&[
        "examples/public/drafts/simple.tal",
        "examples/public/drafts/simple-fair.tal",
    ]);
    let result = temporal(&fair, "everyone_eventually_finishes", "two_workers");
    assert_eq!(result.actual, Actual::Holds);
    assert_eq!(result.depends_on.len(), 1);
    assert_eq!(result.depends_on[0].text, "fair worker_progress");
}

#[test]
fn implied_main_stuttering_counterexample_has_no_fairness_hint() {
    let jobs = check_files(&["tests/fixtures/contracts/implied_main.tal"]);
    let result = temporal(&jobs, "eventually_ready", "main");
    assert_eq!(result.actual, Actual::Counterexample);
    assert_eq!(
        result
            .diagnosis
            .as_ref()
            .map(|diagnosis| diagnosis.kind.as_str()),
        Some("no_fairness_stuttering:main")
    );
}

#[test]
fn allow_stuttering_suppresses_the_no_fairness_hint() {
    let jobs = check_files(&["tests/fixtures/contracts/allow_stuttering.tal"]);
    let result = temporal(&jobs, "eventually_ready", "main");
    assert_eq!(result.actual, Actual::Counterexample);
    assert_eq!(result.diagnosis, None);
}

#[test]
fn fairness_target_scope_matches_tla_lowering() {
    let jobs = check_files(&["tests/fixtures/contracts/fairness_scope.tal"]);
    assert_eq!(
        temporal(&jobs, "every_instance_runs", "per_instance").actual,
        Actual::Holds
    );
    assert_eq!(
        temporal(&jobs, "every_instance_runs", "whole_branch").actual,
        Actual::Counterexample
    );
    assert_eq!(
        temporal(&jobs, "every_instance_runs", "one_instance").actual,
        Actual::Counterexample
    );
}

#[test]
fn fairness_subset_changes_native_liveness_meaning() {
    let jobs = check_files(&["tests/fixtures/contracts/spec_clauses.tal"]);
    assert_eq!(
        temporal(&jobs, "eventually_progress", "full").actual,
        Actual::Counterexample
    );
    assert_eq!(
        temporal(&jobs, "eventually_progress", "subset").actual,
        Actual::Holds
    );
}

#[test]
fn strong_and_environment_fairness_match_recorded_results() {
    let strong = check_files(&["tests/fixtures/contracts/strong_fairness.tal"]);
    assert_eq!(
        temporal(&strong, "eventually_taken", "weak").actual,
        Actual::Counterexample
    );
    assert_eq!(
        temporal(&strong, "eventually_taken", "strong").actual,
        Actual::Holds
    );
    let environment = check_files(&["tests/fixtures/contracts/env_fairness.tal"]);
    assert_eq!(
        temporal(&environment, "eventually_ready", "main").actual,
        Actual::Holds
    );
    assert_eq!(
        temporal(&environment, "eventually_ready", "direct").actual,
        Actual::Holds
    );
}

#[test]
fn temporal_contract_jobs_match_the_recorded_manifest() {
    let jobs = check_files(&["tests/fixtures/contracts/temporal_equality.tal"]);
    let expected = [
        ("agreement", Actual::Counterexample),
        ("equality", Actual::Counterexample),
        ("helper", Actual::Counterexample),
        ("same_spellings", Actual::Holds),
        ("inequality", Actual::Holds),
        ("locals", Actual::Holds),
        ("unused_argument", Actual::Holds),
        ("quantifier_forms", Actual::Holds),
        ("substituted_binder", Actual::Holds),
        ("same_at_some_point", Actual::Holds),
        ("never_sent", Actual::Counterexample),
        ("initially_unsent", Actual::Holds),
    ];
    for (property, outcome) in expected {
        assert_eq!(
            temporal(&jobs, property, "main").actual,
            outcome,
            "{property}"
        );
    }

    let empty = check_files(&["tests/fixtures/contracts/local_empty_types.tal"]);
    let tautology = temporal(&empty, "vacuous_future", "main");
    assert_eq!(tautology.actual, Actual::Holds);
    assert!(tautology.matched);
    assert_eq!(tautology.error, None);
    assert_eq!(
        tautology.reason.as_deref(),
        Some(talia::trace::TAUTOLOGY_REASON)
    );
}

fn tutorial_blocks() -> Vec<String> {
    let markdown = include_str!("../../../docs/learn/tutorial.md");
    let mut blocks = Vec::new();
    let mut current = None;
    for line in markdown.lines() {
        if line == "```talia" || line.starts_with("```talia ") {
            current = Some(String::new());
        } else if line == "```" {
            if let Some(block) = current.take() {
                blocks.push(block);
            }
        } else if let Some(block) = &mut current {
            block.push_str(line);
            block.push('\n');
        }
    }
    blocks
}

#[test]
fn tutorial_orders_progress_depends_on_warehouse_fairness() {
    let blocks = tutorial_blocks();
    let companion = format!("{}\n{}", blocks[1], blocks[2]);
    let (checked, compilation) =
        compile_sources(&[("orders.tal", &blocks[0]), ("orders-run.tal", &companion)]);
    let jobs = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs).jobs;
    assert_eq!(
        temporal(&jobs, "paid_orders_leave_paid", "two_orders").actual,
        Actual::Counterexample
    );
    let fair = temporal(&jobs, "paid_orders_leave_paid", "two_orders_fair");
    assert_eq!(fair.actual, Actual::Holds);
    assert_eq!(fair.depends_on.len(), 1);
    assert_eq!(fair.depends_on[0].text, "fair ship");
}

#[test]
fn fairness_report_explains_failures_and_dependencies_in_source_terms() {
    let jobs = check_files(&["tests/fixtures/contracts/fairness_report.tal"]);

    let weak = temporal(&jobs, "eventually_taken", "weak");
    assert_eq!(weak.actual, Actual::Counterexample);
    let diagnosis = weak.diagnosis.as_ref().unwrap();
    assert_eq!(diagnosis.kind, "fairness_gap");
    assert_eq!(diagnosis.actions.len(), 1);
    let toggle = &diagnosis.actions[0];
    assert_eq!(toggle.name, "toggle");
    assert!(toggle.env);
    assert_eq!(toggle.enabled_pattern, "continuous");

    let intermittent = temporal(&jobs, "eventually_taken", "intermittent");
    assert_eq!(intermittent.actual, Actual::Counterexample);
    let diagnosis = intermittent.diagnosis.as_ref().unwrap();
    assert_eq!(diagnosis.loop_actions, vec!["toggle"]);
    let take = diagnosis
        .actions
        .iter()
        .find(|action| action.name == "take")
        .unwrap();
    assert_eq!(take.enabled_pattern, "intermittent");
    assert_eq!(take.suggested_fairness, "strong fair take");

    let strong = temporal(&jobs, "eventually_taken", "strong");
    assert_eq!(strong.actual, Actual::Holds);
    let mut texts: Vec<_> = strong.depends_on.iter().map(|d| d.text.as_str()).collect();
    texts.sort();
    assert_eq!(texts, ["fair toggle", "strong fair take"]);
    assert_eq!(strong.dependency_note, None);
}

mod step_errors;
mod tool_tlc;
