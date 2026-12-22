//! More oracles of the instance tests:
//!
//! - O4, engine agreement per job: TLC and native in one `--engine parity`
//!   report give one verdict to each job, and the report has no "engines
//!   disagree" (a job under "TLC cannot check" is counted, not compared);
//!   Z3 gives the bounded verdict that the native verdict
//!   of a safety job implies.
//! - O5, a shared run: a job has the verdict that it has when it is the only
//!   job of the run (`--property NAME`).
//! - O6, the frame, by construction (Lean `P3_plain_framed`,
//!   `P3_plain_unframed_fails`, `T3_step`, `T3_unframed_fails`): a step
//!   invariant that holds on each step of the cell alone holds as `a.P` and
//!   `cs.P`, and each read of it is the framed formula; the unframed reading
//!   written in the entry fails when another instance moves.

use crate::generated::{
    cell_forms::Project,
    cell_oracles::Problem,
    cell_run::*,
    cells::Cell,
    harness::{Stats, normalize},
};

fn problem(signature: String, detail: String) -> Problem {
    Problem { signature, detail }
}

/// The kind of the property that a shown job name ends with.
pub fn kind_of(cell: &Cell, shown: &str) -> &'static str {
    let last = shown.rsplit('.').next().unwrap_or(shown);
    if let Some((_, prop)) = cell.live_props().find(|(_, p)| p.name == last) {
        return prop.class();
    }
    if cell.asserts().iter().any(|a| a == last) {
        return "assert";
    }
    "other"
}

fn listed(report: &serde_json::Value, list: &str, job: &RJob) -> bool {
    report["comparison"][list].as_array().is_some_and(|jobs| {
        jobs.iter().any(|c| {
            c["property"] == job.property.as_str() && c["scenario"] == job.scenario.as_str()
        })
    })
}

/// O4 for one `--engine parity` report.
pub fn parity(cell: &Cell, project: &Project, run: &Run, stats: &Stats) -> Vec<Problem> {
    let mut out = Vec::new();
    if run.failed.is_some() {
        return out;
    }
    let tag = format!("O4 parity {}", project.label);
    let native = run.only("native");
    let tlc = run.only("tlc");
    for nj in &native.jobs {
        let kind = kind_of(cell, &nj.shown);
        let Some(tj) = tlc
            .jobs
            .iter()
            .find(|j| j.shown == nj.shown && j.scenario == nj.scenario)
        else {
            out.push(problem(
                format!("{tag}: a {kind} job of native has no TLC job"),
                format!("{}\n{}", nj.property, run.command),
            ));
            continue;
        };
        if listed(&run.report, "tlc_cannot_check", nj)
            || listed(&run.report, "tlc_cannot_check", tj)
        {
            stats.add(&format!("{tag}: TLC cannot check (counted)"), 1);
            continue;
        }
        if tj.actual == "Timeout" || nj.actual == "Timeout" {
            stats.add(&format!("{tag}: timeouts"), 1);
            continue;
        }
        stats.add(&format!("{tag}: jobs compared"), 1);
        if class_of(&tj.actual) != class_of(&nj.actual) {
            out.push(problem(
                format!("{tag}: {kind}: tlc {}, native {}", tj.actual, nj.actual),
                format!(
                    "{} [{}]: {}\n{}",
                    nj.property,
                    nj.scenario,
                    normalize(&tj.error),
                    run.command
                ),
            ));
        }
    }
    let disagree = run.report["comparison"]["engines_disagree_count"]
        .as_u64()
        .unwrap_or(0);
    if disagree > 0 && out.is_empty() {
        out.push(problem(
            format!("{tag}: the report says that the engines disagree"),
            format!("{}\n{}", run.report["comparison"], run.command),
        ));
    }
    out
}

/// O4 for Z3: the bounded verdict of each safety job against native.
pub fn bounded(
    cell: &Cell,
    project: &Project,
    native: &Run,
    symbolic: &Run,
    stats: &Stats,
) -> Vec<Problem> {
    let mut out = Vec::new();
    if native.failed.is_some() {
        return out;
    }
    let tag = format!("O4 symbolic {}", project.label);
    if let Some(failed) = &symbolic.failed {
        if failed.contains("not supported") {
            stats.add(&format!("{tag}: not supported"), 1);
        } else {
            out.push(problem(
                format!("{tag}: {failed}; native has a report"),
                symbolic.text.chars().take(2000).collect(),
            ));
        }
        return out;
    }
    for nj in &native.jobs {
        let kind = kind_of(cell, &nj.shown);
        if !matches!(kind, "invariant" | "step" | "reach") {
            stats.add(&format!("{tag}: {kind} jobs (not compared)"), 1);
            continue;
        }
        let wanted = class_of(&nj.actual);
        let long = nj
            .steps
            .is_some_and(|steps| steps.saturating_sub(1) > LENGTH);
        if !wanted.decided() || long {
            stats.add(&format!("{tag}: no bounded verdict follows"), 1);
            continue;
        }
        let Some(sj) = symbolic
            .jobs
            .iter()
            .find(|j| j.shown == nj.shown && j.scenario == nj.scenario)
        else {
            out.push(problem(
                format!("{tag}: a {kind} job of native has no Z3 job"),
                format!("{}\n{}", nj.property, symbolic.command),
            ));
            continue;
        };
        if sj.error.contains("not supported") || sj.actual == "Timeout" {
            stats.add(&format!("{tag}: not supported or timeout"), 1);
            continue;
        }
        if sj.actual == UNKNOWN {
            stats.add(&format!("{tag}: the solver answers unknown (counted)"), 1);
            continue;
        }
        stats.add(&format!("{tag}: jobs compared"), 1);
        if class_of(&sj.actual) != wanted {
            out.push(problem(
                format!("{tag}: {kind}: z3 {}, native {}", sj.actual, nj.actual),
                format!(
                    "{} [{}]: {}\n{}\n{}",
                    nj.property,
                    nj.scenario,
                    normalize(&sj.error),
                    native.command,
                    symbolic.command
                ),
            ));
        }
    }
    out
}

/// O5: one job of the full run against the run with this job alone.
pub fn shared(
    cell: &Cell,
    project: &Project,
    job: &RJob,
    single: &Run,
    stats: &Stats,
) -> Vec<Problem> {
    let kind = kind_of(cell, &job.shown);
    let tag = format!("O5 {} {}", single.engine, project.label);
    if let Some(failed) = &single.failed {
        return vec![problem(
            format!("{tag}: --property of a {kind} job: {failed}"),
            format!(
                "{}\n{}",
                job.property,
                single.text.chars().take(1500).collect::<String>()
            ),
        )];
    }
    let alone: Vec<&RJob> = single
        .jobs
        .iter()
        .filter(|j| j.shown == job.shown && j.scenario == job.scenario)
        .collect();
    if alone.len() != 1 {
        return vec![problem(
            format!(
                "{tag}: --property of a {kind} job selects {} jobs",
                alone.len()
            ),
            format!("{}\n{}", job.property, single.command),
        )];
    }
    stats.add(&format!("{tag}: jobs compared"), 1);
    if class_of(&alone[0].actual) == class_of(&job.actual) {
        return Vec::new();
    }
    vec![problem(
        format!(
            "{tag}: a {kind} job is {} in the shared run and {} alone",
            job.actual, alone[0].actual
        ),
        format!("{} [{}]\n{}", job.property, job.scenario, single.command),
    )]
}

/// O6: the verdicts that the construction fixes. `good` names hold; `bad`
/// names fail.
pub fn fixed(
    project: &Project,
    run: &Run,
    good: &[String],
    bad: &[String],
    stats: &Stats,
) -> Vec<Problem> {
    let mut out = Vec::new();
    let tag = format!("O6 {} {}", run.engine, project.label);
    if let Some(failed) = &run.failed {
        if run.rejected {
            out.push(problem(format!("{tag}: {failed}"), run.text.clone()));
        }
        return out;
    }
    for (names, wanted, what) in [(good, Class::Good, "framed"), (bad, Class::Bad, "unframed")] {
        for name in names {
            let got = run.group(project, std::slice::from_ref(name));
            stats.add(&format!("{tag}: {what} jobs compared"), 1);
            if got != wanted {
                let which = if project.own.contains(name) {
                    "entry property"
                } else {
                    "step invariant of the cell"
                };
                out.push(problem(
                    format!(
                        "{tag}: the {what} {which} {}; by construction it {}",
                        got.text(),
                        wanted.text()
                    ),
                    format!("{name}\n{}", run.command),
                ));
            }
        }
    }
    out
}
