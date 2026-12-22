use crate::support;

use std::{collections::BTreeSet, time::Duration};
use talia::{backend, check, explore, parser, symbolic, trace};

fn compile(source: &str) -> (check::Checked, backend::Compilation) {
    let checked = check::check(parser::parse("symbolic-test.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

fn check_source(source: &str, length: usize) -> trace::Report {
    let (checked, compilation) = compile(source);
    symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        length,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    )
}

fn z3_available() -> bool {
    symbolic::solver::discover().is_ok()
}

fn actual(report: &trace::Report, property: &str) -> trace::Actual {
    report
        .jobs
        .iter()
        .find(|job| job.property == property)
        .unwrap()
        .actual
        .clone()
}

fn check_inductive(source: &str, property: &str) -> trace::Report {
    let (checked, mut compilation) = compile(source);
    compilation
        .artifacts
        .jobs
        .retain(|job| job.property == property);
    symbolic::check_inductive(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        Duration::from_secs(30),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        None,
    )
}

mod tool_z3;
