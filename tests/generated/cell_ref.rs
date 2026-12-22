//! The Lean reference as an oracle.
//! The reference (`proofs/Talia/Ref/`) states
//! what a module means alone and under `inst`, directly and with no rewrite. It
//! reads the files of a generated project as they are written, so the
//! generator prints nothing a second time. `reference_agrees` runs it beside
//! `talia check` and compares job by job:
//!
//! - a job of talia has the verdict of the reference (native and TLC: the same
//!   word; Z3: a Counterexample or a Witness of Z3 is one of the reference);
//! - a failing job of an indexed instance names an index that fails in the
//!   reference;
//! - talia has no job that the reference does not have, on native the two count
//!   the same reachable states, and talia gives a report for each model that the
//!   reference decides.
//!
//! The reference never guesses: a form outside its syntax, or a case that
//! the instance rules do not decide, is `refused(reason)`. Refused jobs and refused
//! models are counted by reason and are no finding.
//!
//! `TALIA_REF_BIN` names the runner (`proofs/.lake/build/bin/talia-ref` after
//! `lake build talia-ref` in `proofs/`).

use std::{collections::BTreeMap, path::Path, process::Command};

use crate::generated::{
    cell_forms::{Kind, Project, Shape, build},
    cell_forms2::more_forms,
    cell_forms3::{assert_cell, assert_forms, binder_cell, binder_forms, key, use_cell, use_forms},
    cell_oracles::{Problem, show},
    cell_run::*,
    cell_tests::{Found, found},
    cells::Cell,
    harness::*,
};

/// The Lean runner, when `TALIA_REF_BIN` names a file.
pub fn ref_bin() -> Option<String> {
    std::env::var("TALIA_REF_BIN")
        .ok()
        .filter(|path| !path.is_empty() && Path::new(path).is_file())
}

/// What the reference printed for one project.
pub struct RefRun {
    pub states: Option<u64>,
    /// The name of a job with no index, its verdict, and each index that fails.
    pub jobs: BTreeMap<String, (String, Vec<String>)>,
    /// The reason why the reference refuses the whole model.
    pub all: Option<String>,
    pub failed: Option<String>,
    pub text: String,
}

/// Runs the reference on `main.tal` of a folder that holds the project files.
pub fn run_reference(bin: &str, dir: &Path) -> RefRun {
    let mut run = RefRun {
        states: None,
        jobs: BTreeMap::new(),
        all: None,
        failed: None,
        text: String::new(),
    };
    let output = match Command::new(bin).arg("main.tal").current_dir(dir).output() {
        Ok(output) => output,
        Err(error) => {
            run.failed = Some(format!("{bin}: {error}"));
            return run;
        }
    };
    run.text = String::from_utf8_lossy(&output.stdout).into_owned();
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        run.failed = Some(format!("{} {}", output.status, stderr.trim()));
        return run;
    }
    for line in run.text.lines() {
        let parts: Vec<&str> = line.split('\t').collect();
        match parts.as_slice() {
            ["states", count] => run.states = count.parse().ok(),
            ["all", reason] => run.all = Some(reason.to_string()),
            ["job", name, verdict, rest @ ..] => {
                let indexes = rest
                    .first()
                    .map(|text| {
                        text.split(", ")
                            .filter(|index| !index.is_empty())
                            .map(str::to_string)
                            .collect()
                    })
                    .unwrap_or_default();
                run.jobs
                    .insert(name.to_string(), (verdict.to_string(), indexes));
            }
            _ => {}
        }
    }
    run
}

/// The reason of a refusal, short enough for a counter.
fn reason_of(verdict: &str) -> String {
    let inner = verdict
        .strip_prefix("refused(")
        .and_then(|text| text.strip_suffix(')'))
        .unwrap_or(verdict);
    inner.chars().take(90).collect()
}

fn problem(signature: String, detail: String) -> Problem {
    Problem { signature, detail }
}

/// The jobs of one talia run against the reference.
pub fn compare(engine: &str, run: &Run, reference: &RefRun, stats: &Stats) -> Vec<Problem> {
    let detail = |what: String| format!("{what}\n{}the reference:\n{}", show(run), reference.text);
    if let Some(failed) = &reference.failed {
        return vec![problem(
            "R: the reference gives no result".into(),
            detail(failed.clone()),
        )];
    }
    if let Some(reason) = &reference.all {
        if engine == "native" {
            stats.add("models that the reference refuses whole", 1);
            stats.add(&format!("refused whole: {}", reason_of(reason)), 1);
        }
        return Vec::new();
    }
    if let Some(failed) = &run.failed {
        // The reference decides this model, so a refusal of talia is a false refusal
        // (`second init`, `duplicate property name` on the builds of 2026-11-12).
        let text: String = failed.chars().take(70).collect();
        return vec![problem(
            format!("R {engine}: talia gives no report where the reference decides: {text}"),
            detail(run.text.chars().take(1500).collect()),
        )];
    }
    let exact = matches!(engine, "native" | "tlc");
    // An evaluation fault of one property makes each job of a talia run a ToolError. The
    // reference refuses the property with the fault and still decides the other ones.
    let fault = reference.jobs.values().any(|(verdict, _)| {
        verdict.starts_with("refused(fault:")
            || verdict.contains("a division with a negative operand")
    });
    let mut out = Vec::new();
    for job in &run.jobs {
        let Some((verdict, indexes)) = reference.jobs.get(&job.shown) else {
            out.push(problem(
                format!("R {engine}: talia has a job that the reference does not have"),
                detail(format!("the job {}", job.property)),
            ));
            continue;
        };
        if verdict.starts_with("refused(") {
            stats.add(&format!("jobs refused ({engine})"), 1);
            if engine == "native" {
                stats.add(&format!("refused: {}", reason_of(verdict)), 1);
            }
            continue;
        }
        let actual = job.actual.as_str();
        if actual == "ToolError" && fault {
            stats.add(
                &format!("jobs not compared: an evaluation fault in the model ({engine})"),
                1,
            );
            continue;
        }
        if actual != verdict {
            if !exact && !matches!(actual, "Counterexample" | "Witness") {
                stats.add(
                    &format!("jobs with a bounded result, not compared ({engine})"),
                    1,
                );
                continue;
            }
            out.push(problem(
                format!("R {engine}: talia {actual}, the reference {verdict}"),
                detail(format!("the job {}", job.property)),
            ));
            continue;
        }
        let fails = matches!(actual, "Counterexample" | "Unreachable");
        if job.index.is_some() && fails && !indexes.contains(&job.property) {
            out.push(problem(
                format!("R {engine}: talia names an index that does not fail in the reference"),
                detail(format!(
                    "the job {}; the reference: {indexes:?}",
                    job.property
                )),
            ));
            continue;
        }
        stats.add(&format!("jobs compared ({engine})"), 1);
    }
    if engine == "native" {
        let theirs = run.report["jobs"]
            .as_array()
            .and_then(|jobs| jobs.first())
            .and_then(|job| job["states"].as_u64());
        if let (Some(theirs), Some(ours)) = (theirs, reference.states)
            && theirs != ours
        {
            out.push(problem(
                "R native: talia and the reference count other reachable states".into(),
                detail(format!("talia {theirs}, the reference {ours}")),
            ));
        }
    }
    out
}

/// The forms of one seed: the cell alone, plain, indexed and by hand; `maps`
/// and nesting; the binder writings; the `use` writings; the assert forms.
pub fn forms(cell: &Cell, shape: &Shape) -> Vec<Project> {
    let mut out = Vec::new();
    for kind in [Kind::Alone, Kind::Plain(2), Kind::Indexed, Kind::Hand] {
        out.push(build(cell, &shape.with(kind)));
    }
    out.extend(more_forms(cell, shape));
    let binders = binder_cell(cell);
    for form in binder_forms(&binders, shape) {
        let mut project = form.project;
        project.label = format!("binder-{}", project.label);
        out.push(project);
    }
    let used = use_cell(cell);
    let (one, split) = use_forms(&used, shape, Kind::Plain(2), key(&used).is_multiple_of(4));
    for mut project in std::iter::once(one).chain(split) {
        project.label = format!("use-{}", project.label);
        out.push(project);
    }
    let asserted = assert_cell(cell);
    for (mut project, _) in assert_forms(&asserted, shape) {
        project.label = format!("assert-{}", project.label);
        out.push(project);
    }
    out
}

/// R: each form on native against the reference; two forms of the seed on TLC
/// and Z3 (TLC starts one process per temporal job).
pub fn check_reference(
    cfg: &Config,
    cell: &Cell,
    shape: &Shape,
    dir: &Path,
    engines: &[String],
    stats: &Stats,
) -> Vec<Found> {
    let Some(bin) = ref_bin() else {
        stats.add("seeds not run: TALIA_REF_BIN names no runner", 1);
        return Vec::new();
    };
    let projects = forms(cell, shape);
    let first = (key(cell) as usize) % projects.len();
    let second = (first + 5) % projects.len();
    let mut out = Vec::new();
    for (at, project) in projects.iter().enumerate() {
        let folder = dir.join(&project.label);
        let mut reference = None;
        for engine in engines {
            if engine != "native" && at != first && at != second {
                continue;
            }
            let run = run_project(cfg, &folder, project, engine);
            let reference = reference.get_or_insert_with(|| run_reference(&bin, &folder));
            if engine == "native" {
                stats.add("models compared", 1);
            }
            let problems = compare(engine, &run, reference, stats);
            out.extend(found(problems, &[project], &[&run]));
        }
    }
    out
}
