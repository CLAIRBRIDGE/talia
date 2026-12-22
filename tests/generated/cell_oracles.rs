//! The oracles of the instance tests. Each is a rule that exists:
//!
//! - O1, twin equality: an indexed instance gives the verdicts of the same
//!   model written by hand with one plain instance per index (the rule of
//!   instances: "A property that reads `nodes[n].P` gives the verdict of the
//!   same model with one plain instance per index"; tests
//!   `instance_jobs::indexed_jobs_equal_hand_models_on_*`).
//! - O2, the cell alone: with a FREE entry and a finite non-empty index set,
//!   `cs.P` holds iff P holds for the cell alone (Lean `T2_inv`, `T3_step`,
//!   `T4_reach`; `P1_plain`, `P2_plain` for a plain instance). With a LINKED
//!   entry that still makes only steps of the cell, P of the cell alone gives
//!   the job (Lean `G3_of_cell`, `G4_of_cell`), and a witness of the job gives
//!   one of the cell alone (`G5_to_cell`); never the converse
//!   (`G3_converse_fails`). An entry that calls an action outside the step of
//!   the cell gives no rule at all (`G3_needs_R`). An empty index set: each
//!   job holds with the mark `tautology` (`T5_empty`).
//! - O3, no silent miss: each declared property is a job under its shown
//!   name, or a warning of kind `not_checked_yet` names it, or a `check` list
//!   leaves it out.
//! - O7, names: no hidden name in the output, each file label names a file of
//!   the project, and a failing job of an indexed instance names an index
//!   whose hand twin fails ("a
//!   failing job names the index").

use crate::generated::{
    cell_forms::{Link, Project},
    cell_run::*,
    cells::Cell,
    harness::Stats,
};

/// A broken rule: a signature that is equal on each seed, and the detail.
pub struct Problem {
    pub signature: String,
    pub detail: String,
}

fn problem(signature: String, detail: String) -> Problem {
    Problem { signature, detail }
}

pub fn show(run: &Run) -> String {
    let mut out = format!("{}\n", run.command);
    if let Some(failed) = &run.failed {
        out.push_str(&format!("  {failed}\n"));
    }
    for job in &run.jobs {
        out.push_str(&format!(
            "  {} [{}] {}: {}{}\n",
            job.property,
            job.scenario,
            job.engine,
            job.actual,
            if job.reason.is_empty() {
                String::new()
            } else {
                format!(" ({})", job.reason)
            }
        ));
    }
    for (kind, message) in &run.warnings {
        out.push_str(&format!("  warning {kind}: {message}\n"));
    }
    out
}

/// A run that crashed (a finding in each test) or gave no report (counted).
pub fn run_problems(project: &Project, run: &Run, stats: &Stats) -> Vec<Problem> {
    let mut out = Vec::new();
    let tag = format!("{} on {}", project.label, run.engine);
    match &run.failed {
        Some(failed) if failed.starts_with("crash") => {
            out.push(problem(format!("{tag}: {failed}"), run.text.clone()))
        }
        Some(failed) => {
            let short: String = failed.chars().take(70).collect();
            stats.add(&format!("{tag}: {short}"), 1)
        }
        None => {}
    }
    out
}

/// O7 on the JSON report of a run: no hidden name, and each file label names
/// a file of the project.
pub fn name_problems(project: &Project, run: &Run) -> Vec<Problem> {
    let mut out = Vec::new();
    let tag = format!("{} on {}", project.label, run.engine);
    if let Some(name) = hidden_name(&run.text) {
        out.push(problem(
            format!("O7 {tag}: a hidden name in the JSON report"),
            format!("{name}\n{}", excerpt(&run.text, &name)),
        ));
    }
    if let Some(label) = foreign_file(&run.report, project) {
        out.push(problem(
            format!("O7 {tag}: a file label names no file of the project"),
            label,
        ));
    }
    out
}

fn excerpt(text: &str, needle: &str) -> String {
    let at = text.find(needle).unwrap_or(0);
    let start = text[..at]
        .char_indices()
        .rev()
        .nth(200)
        .map_or(0, |(i, _)| i);
    text[start..].chars().take(500).collect()
}

/// O1 (and the index part of O7) for two forms of one model on one engine.
pub fn twins(
    cell: &Cell,
    left: (&Project, &Run),
    right: (&Project, &Run),
    stats: &Stats,
) -> Vec<Problem> {
    let (lp, lr) = left;
    let (rp, rr) = right;
    let engine = &lr.engine;
    let mut out = Vec::new();
    let detail = || format!("{}\n{}", show(lr), show(rr));
    match (&lr.failed, &rr.failed) {
        (None, None) => {}
        (Some(a), Some(b)) => {
            stats.add(&format!("O1 {engine}: both forms gave no report"), 1);
            if lr.rejected && rr.rejected && a != b {
                stats.add(&format!("O1 {engine}: two texts of refusal"), 1);
            }
            return out;
        }
        (a, b) => {
            let which = if a.is_some() { &lp.label } else { &rp.label };
            let failed = a.as_ref().or(b.as_ref()).unwrap();
            let other = if a.is_some() { &rp.label } else { &lp.label };
            out.push(problem(
                format!("O1 {engine}: {which} {failed}; {other} has a report"),
                detail(),
            ));
            return out;
        }
    }
    let mut compare = |what: &str, lnames: &[String], rnames: &[String], may_wait: bool| {
        let l = lr.group(lp, lnames);
        let r = rr.group(rp, rnames);
        if may_wait && (l == Class::Missing || r == Class::Missing) {
            let warned = |run: &Run, names: &[String]| names.iter().all(|n| run.not_checked_yet(n));
            if (l != Class::Missing || warned(lr, lnames))
                && (r != Class::Missing || warned(rr, rnames))
            {
                stats.add(
                    &format!("O1 {engine}: {what} jobs not checked yet (skipped)"),
                    1,
                );
                return;
            }
        }
        if l.unknown() || r.unknown() {
            stats.add(
                &format!("O1 {engine}: no verdict: unknown or timeout (counted)"),
                1,
            );
            return;
        }
        stats.add(&format!("O1 {engine}: jobs compared"), 1);
        if l != r {
            out.push(problem(
                format!(
                    "O1 {engine}: {what}: {} {}, {} {}",
                    lp.label,
                    l.text(),
                    rp.label,
                    r.text()
                ),
                format!("{lnames:?} against {rnames:?}\n{}", detail()),
            ));
        }
    };
    for (_, prop) in cell.live_props() {
        compare(
            prop.class(),
            &lp.job_names(&prop.name),
            &rp.job_names(&prop.name),
            prop.class() == "reach",
        );
    }
    // An assert of an instance is a job of that instance: `cs.a0_ok`, `c0.a0_ok`.
    for name in cell.asserts() {
        compare("assert", &lp.job_names(&name), &rp.job_names(&name), true);
    }
    for name in &lp.own {
        compare(
            "entry property",
            std::slice::from_ref(name),
            std::slice::from_ref(name),
            false,
        );
    }
    // O7: the index that a failing job names fails in the twin by hand.
    for (indexed, hand, hand_project) in [(lr, rr, rp), (rr, lr, lp)] {
        if hand_project.indexes.is_empty() {
            continue;
        }
        for job in &indexed.jobs {
            let (Some(index), Class::Bad) = (&job.index, class_of(&job.actual)) else {
                continue;
            };
            let Some(at) = hand_project.indexes.iter().position(|i| i == index) else {
                out.push(problem(
                    format!("O7 {engine}: a job names an index outside the set"),
                    format!("{}\n{}", job.property, detail()),
                ));
                continue;
            };
            let prop = job.shown.rsplit('.').next().unwrap_or("");
            let name = format!("{}.{prop}", hand_project.paths[at]);
            let twin = hand.group(hand_project, std::slice::from_ref(&name));
            stats.add(&format!("O7 {engine}: named indexes compared"), 1);
            if twin == Class::Good {
                out.push(problem(
                    format!("O7 {engine}: a failing job names an index whose twin holds"),
                    format!("{} against {name}\n{}", job.property, detail()),
                ));
            }
        }
    }
    out
}

/// The safety verdict that a bounded engine can show for a verdict of the
/// complete search: a counterexample or a witness longer than the bound is
/// not seen.
fn in_bound(engine: &str, alone: &Run, project: &Project, name: &str) -> bool {
    if engine != "symbolic" {
        return true;
    }
    alone
        .jobs_named(name, project.scenario.as_deref(), None)
        .all(|job| {
            job.steps
                .is_none_or(|steps| steps.saturating_sub(1) <= LENGTH)
        })
}

/// O2: the jobs of `run` against the native run of the cell alone.
pub fn follows(
    cell: &Cell,
    alone: (&Project, &Run),
    form: (&Project, &Run),
    link: &Link,
    stats: &Stats,
) -> Vec<Problem> {
    let (ap, ar) = alone;
    let (fp, fr) = form;
    let engine = &fr.engine;
    let tag = format!("O2 {engine} {}", fp.label);
    let mut out = Vec::new();
    if ar.failed.is_some() || fr.failed.is_some() {
        if ar.failed.is_none() && fr.rejected {
            out.push(problem(
                format!(
                    "{tag}: {}; the cell alone has a report",
                    fr.failed.clone().unwrap()
                ),
                format!("{}\n{}", show(ar), fr.text),
            ));
        } else {
            stats.add(&format!("{tag}: no report (skipped)"), 1);
        }
        return out;
    }
    let detail = || format!("{}\n{}", show(ar), show(fr));
    // The empty index set (Lean `T5_empty`).
    if let Some(empty) = &fp.empty {
        for (_, prop) in cell.live_props() {
            for name in fp.job_names(&prop.name) {
                let jobs: Vec<&RJob> = fr.jobs_named(&name, Some(empty.as_str()), None).collect();
                if jobs.is_empty() && prop.class() == "reach" && fr.not_checked_yet(&name) {
                    continue;
                }
                stats.add(&format!("{tag}: jobs of an empty index set"), 1);
                let right = jobs.len() == 1
                    && class_of(&jobs[0].actual) == Class::Good
                    && jobs[0].reason == "tautology";
                if !right {
                    out.push(problem(
                        format!(
                            "{tag}: a {} job of an empty index set is not `always true`",
                            prop.class()
                        ),
                        format!("{name} in scenario {empty}\n{}", detail()),
                    ));
                }
            }
        }
    }
    for (_, prop) in cell.live_props() {
        let names = fp.job_names(&prop.name);
        let got = fr.group(fp, &names);
        let wanted = ar.group(ap, std::slice::from_ref(&prop.name));
        let kind = prop.class();
        if got == Class::Missing && kind == "reach" && names.iter().all(|n| fr.not_checked_yet(n)) {
            stats.add(&format!("{tag}: reach jobs not checked yet (skipped)"), 1);
            continue;
        }
        if got.unknown() {
            stats.add(
                &format!("{tag}: no verdict: unknown or timeout (counted)"),
                1,
            );
            continue;
        }
        if prop.always_true() {
            // True in each behaviour by its form, whatever the entry is. A run
            // that stops at a run-time error gives no verdict to any job: then
            // the cell alone does not hold it either, and nothing is compared.
            if wanted != Class::Good {
                stats.add(&format!("{tag}: the cell alone gives {}", wanted.text()), 1);
                continue;
            }
            stats.add(&format!("{tag}: always-true jobs"), 1);
            if got != Class::Good {
                out.push(problem(
                    format!("{tag}: a property that is always true {}", got.text()),
                    format!("{names:?}\n{}", detail()),
                ));
            }
            continue;
        }
        if kind == "temporal" {
            stats.add(&format!("{tag}: temporal jobs (no rule)"), 1);
            continue;
        }
        if cell.id {
            stats.add(&format!("{tag}: the params differ by index (no rule)"), 1);
            continue;
        }
        if !wanted.decided() {
            stats.add(&format!("{tag}: the cell alone gives {}", wanted.text()), 1);
            continue;
        }
        if !in_bound(engine, ar, ap, &prop.name) {
            stats.add(&format!("{tag}: over the bound (skipped)"), 1);
            continue;
        }
        if link.outside {
            stats.add(
                &format!("{tag}: the entry calls outside the cell step (no rule)"),
                1,
            );
            continue;
        }
        let (broken, rule) = if link.free() {
            (got != wanted, "free entry")
        } else if kind == "reach" {
            // G5_to_cell: a witness of the job gives one of the cell alone.
            (wanted == Class::Bad && got != Class::Bad, "linked entry")
        } else {
            // G3_of_cell, G4_of_cell: P of the cell alone gives the job.
            (wanted == Class::Good && got != Class::Good, "linked entry")
        };
        stats.add(&format!("{tag}: {rule} jobs compared"), 1);
        if broken {
            out.push(problem(
                format!(
                    "{tag}: {rule}: {kind} {} for the cell alone, the job {}",
                    wanted.text(),
                    got.text()
                ),
                format!("{names:?}\n{}", detail()),
            ));
        }
    }
    out
}

/// O3: a declared property with no job, no warning and no `check` list that
/// leaves it out.
pub fn silent(cell: &Cell, project: &Project, run: &Run, stats: &Stats) -> Vec<Problem> {
    let mut out = Vec::new();
    if run.failed.is_some() {
        return out;
    }
    let tag = format!("O3 {} {}", run.engine, project.label);
    let mut names: Vec<(String, &str)> = Vec::new();
    for (_, prop) in cell.live_props() {
        for name in project.job_names(&prop.name) {
            names.push((name, prop.class()));
        }
    }
    for name in &project.own {
        names.push((name.clone(), "entry property"));
    }
    for (name, kind) in names {
        if run.jobs.iter().any(|job| job.shown == name) {
            stats.add(&format!("{tag}: properties with a job"), 1);
        } else if run.not_checked_yet(&name) {
            stats.add(
                &format!("{tag}: {kind} with the warning not_checked_yet"),
                1,
            );
        } else if !project.check.is_empty() && !project.check.contains(&name) {
            stats.add(&format!("{tag}: left out by a check list"), 1);
        } else if project.needs_check && project.check.is_empty() {
            stats.add(
                &format!("{tag}: {kind} under maps with no check list (no job, no warning)"),
                1,
            );
        } else {
            out.push(problem(
                format!("{tag}: a {kind} has no job and no warning"),
                format!("{name}\n{}", show(run)),
            ));
        }
    }
    for name in cell.asserts().iter().flat_map(|a| project.job_names(a)) {
        let warned = run.not_checked_yet(&name);
        if run.jobs.iter().any(|job| job.shown == name) {
            stats.add(&format!("{tag}: asserts with a job"), 1);
        } else if warned {
            stats.add(
                &format!("{tag}: assert with the warning not_checked_yet"),
                1,
            );
        } else if !project.check.is_empty() {
            stats.add(&format!("{tag}: left out by a check list"), 1);
        } else {
            out.push(problem(
                format!("{tag}: an assert has no job and no warning"),
                format!("{name}\n{}", show(run)),
            ));
        }
    }
    out
}
