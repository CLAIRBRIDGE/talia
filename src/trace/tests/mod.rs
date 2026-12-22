use super::*;
use crate::{backend, check, modules, parser};

mod colours;
mod comparison;
mod decoding;
#[cfg(unix)]
mod delta_corpus;
mod deltas;
mod engines;
mod fairness;
mod forms;
mod key_text;
mod memory_end;
mod reports;

pub(super) fn require_tlc(test: &str) -> (String, PathBuf) {
    crate::test_tools::require_tool("Java/TLC", discover(), test)
}

#[cfg(unix)]
pub(super) fn executable_script(path: &Path, source: &str) {
    use std::os::unix::fs::PermissionsExt;
    fs::write(path, source).unwrap();
    let mut permissions = fs::metadata(path).unwrap().permissions();
    permissions.set_mode(0o755);
    fs::set_permissions(path, permissions).unwrap();
}

pub(super) fn simple() -> (Checked, Build) {
    let mut declarations = parser::parse(
        "simple.tal",
        include_str!("../../../examples/public/drafts/simple.tal"),
    )
    .unwrap();
    declarations.extend(
        parser::parse(
            "simple-execution.tal",
            include_str!("../../../examples/public/drafts/simple-execution.tal"),
        )
        .unwrap(),
    );
    let checked = check::check(declarations).unwrap();
    let build = backend::emit(&checked, "Model").unwrap();
    (checked, build)
}

pub(super) fn contract(path: &str) -> (Checked, Build) {
    let source = std::fs::read_to_string(path).unwrap();
    let declarations = parser::parse(path, &source).unwrap();
    let checked = check::check(declarations).unwrap();
    let build = backend::emit(&checked, "Model").unwrap();
    (checked, build)
}

pub(super) fn rendered_job(
    engine: &str,
    actual: Actual,
    matched: bool,
    states: Option<u64>,
    transitions: Option<usize>,
) -> JobReport {
    JobReport {
        property: "safe".into(),
        kind: "invariant".into(),
        scenario: "main".into(),
        spec: "main".into(),
        step: false,
        source: Span {
            file: "model.tal".into(),
            line: 12,
            column: 1,
            start: 0,
            end: 1,
            node: None,
        },
        expected: "Holds".into(),
        actual,
        matched,
        states,
        trace: None,
        error: None,
        reason: None,
        engine: engine.into(),
        bound: None,
        transitions,
        transitions_by_site: vec![],
        symmetry: None,
        diagnosis: None,
        depends_on: vec![],
        incomplete: None,
        dependency_note: None,
        view: None,
        index_name: None,
        index_results: vec![],
        replay: None,
    }
}

pub(super) fn rendered_report(jobs: Vec<JobReport>) -> Report {
    Report {
        stopped: None,
        jobs,
        warnings: vec![],
        bound: None,
        graph: None,
        graph_omitted: None,
        graph_dir: None,
        selection: None,
        comparison: None,
        names: crate::modules::NameTable::default(),
        clauses: vec![],
    }
}

mod sharing;
mod view_comparison;
