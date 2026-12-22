use crate::support;

use std::{fs, process::Command, time::Duration};
use talia::{
    backend, check, explore, parser, symbolic,
    trace::{Actual, JobReport, TraceEnd},
};

const LENGTH: usize = 8;

fn z3_available() -> bool {
    symbolic::solver::discover().is_ok()
}

fn compile_sources(sources: &[(String, String)]) -> (check::Checked, backend::Compilation) {
    let mut declarations = Vec::new();
    for (name, source) in sources {
        declarations.extend(parser::parse(name, source).unwrap());
    }
    let checked = check::check(declarations).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

fn compile_files(paths: &[&str]) -> (check::Checked, backend::Compilation) {
    compile_sources(
        &paths
            .iter()
            .map(|path| (path.to_string(), fs::read_to_string(path).unwrap()))
            .collect::<Vec<_>>(),
    )
}

fn both(
    checked: &check::Checked,
    compilation: &backend::Compilation,
    length: usize,
) -> Vec<(JobReport, JobReport)> {
    let jobs = compilation
        .artifacts
        .jobs
        .iter()
        .filter(|job| job.kind == "temporal")
        .cloned()
        .collect::<Vec<_>>();
    assert!(!jobs.is_empty());
    let native = explore::check(&compilation.source, checked, &jobs).jobs;
    let z3 = symbolic::check(
        &compilation.source,
        checked,
        &jobs,
        length,
        Duration::from_secs(120),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    )
    .jobs;
    native.into_iter().zip(z3).collect()
}

fn lasso_steps(job: &JobReport) -> usize {
    let trace = job.trace.as_ref().expect("counterexample trace");
    let steps = trace.steps.len() - 1;
    match trace.end {
        Some(TraceEnd::Loop { step }) => {
            assert!(
                step < steps,
                "{}: loop start {step} of {steps}",
                job.property
            );
            steps
        }
        Some(TraceEnd::Stuttering { step }) => {
            assert_eq!(step, steps, "{}", job.property);
            steps + 1
        }
        None => panic!("{}: a lasso trace has no loop marker", job.property),
    }
}

fn assert_agrees(label: &str, pairs: &[(JobReport, JobReport)], length: usize) {
    for (native, z3) in pairs {
        let name = format!(
            "{label}: {} [{}/{}]",
            native.property, native.scenario, native.spec
        );
        assert_eq!(
            (&native.property, &native.scenario, &native.spec),
            (&z3.property, &z3.scenario, &z3.spec),
            "{name}"
        );
        assert_eq!(z3.engine, "symbolic", "{name}");
        match native.actual {
            Actual::Counterexample => {
                let needed = lasso_steps(native);
                if needed <= length {
                    assert_eq!(z3.actual, Actual::Counterexample, "{name}: {:?}", z3.error);
                    assert!(lasso_steps(z3) <= needed, "{name}");
                } else {
                    assert!(
                        matches!(z3.actual, Actual::Counterexample | Actual::BoundedHolds),
                        "{name}: {:?}",
                        z3.actual
                    );
                }
            }
            Actual::Holds if native.reason.as_deref() == Some(talia::trace::TAUTOLOGY_REASON) => {
                assert_eq!(z3.actual, Actual::Holds, "{name}: {:?}", z3.error);
                assert_eq!(z3.reason, native.reason, "{name}");
            }
            Actual::Holds => {
                assert_eq!(z3.actual, Actual::BoundedHolds, "{name}: {:?}", z3.error);
                assert_eq!(z3.bound, Some(length), "{name}");
                assert!(z3.trace.is_none(), "{name}");
            }
            Actual::ToolError => {
                assert_eq!(z3.actual, Actual::ToolError, "{name}");
                assert_eq!(z3.error, native.error, "{name}");
            }
            ref other => panic!("{name}: unexpected native outcome {other:?}"),
        }
        if z3.actual == Actual::Counterexample {
            lasso_steps(z3);
            let replay = z3
                .replay
                .as_ref()
                .expect("a replay mark on the symbolic lasso");
            assert!(replay.checked, "{name}: {replay:?}");
            assert_eq!(replay.path, Some(true), "{name}");
            assert_eq!(replay.property, Some(true), "{name}");
            assert_eq!(replay.fairness, Some(true), "{name}");
        }
    }
}

fn outcome<'a>(pairs: &'a [(JobReport, JobReport)], property: &str, case: &str) -> &'a JobReport {
    &pairs
        .iter()
        .find(|(native, _)| {
            native.property == property && (native.spec == case || native.scenario == case)
        })
        .unwrap_or_else(|| panic!("no job {property} in {case}"))
        .1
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

mod tool_z3;
