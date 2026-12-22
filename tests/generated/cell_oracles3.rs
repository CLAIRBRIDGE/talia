//! The oracles of the third group of instance tests, each a TWIN IN ONE RUN or
//! a twin of two writings:
//!
//! - A1, binder writings (Lean
//!   `BF.pol_bind_act`): one step formula with its primed value inline, bound
//!   by a `let`, in the domain of `any` / `all`, and in the condition of an
//!   `if` has one verdict in each form of the cell. By construction (Lean
//!   `TemporalRead.angle_needs_change`): for an instance that never moves,
//!   `always { eventually { F } }` fails and `eventually { always { F } }`
//!   holds, for each step formula F.
//! - A2, `use` writings: a job
//!   `a.P` has one verdict when the module of `a` is one file and when it
//!   loads its declarations with `use`; the two runs have the same jobs.
//! - A3, an assert against its invariant twin (`cell_forms3::assert_cell` has
//!   the rule), and no assert is silent (O3).
//! - A4, the reach of an indexed instance: the
//!   twin by hand, and `index_results` has one entry per index, each with the
//!   verdict of the plain instance of that index. The field is absent when
//!   each index has the same bounded miss or stop (the design says so).

use crate::generated::{
    cell_forms::{Project, Shape},
    cell_forms3::*,
    cell_oracles::{Problem, show},
    cell_run::*,
    cells::{Cell, Prop},
    harness::Stats,
};

pub fn problem(signature: String, detail: String) -> Problem {
    Problem { signature, detail }
}

/// A form that is refused while the cell alone has a report.
pub fn refused(tag: &str, run: &Run, alone: &Run) -> Vec<Problem> {
    match (&run.failed, run.rejected, &alone.failed) {
        (Some(failed), true, None) => vec![problem(
            format!("{tag}: {failed}; the cell alone has a report"),
            run.text.chars().take(2000).collect(),
        )],
        _ => Vec::new(),
    }
}

pub fn job_name(path: &str, prop: &str) -> String {
    if path.is_empty() {
        prop.to_string()
    } else {
        format!("{path}.{prop}")
    }
}

/// The live writings of the step formula `group`: `ae1a` to `ae1d`.
pub fn writings(cell: &Cell, group: u8) -> Vec<&Prop> {
    cell.live_props()
        .map(|(_, p)| p)
        .filter(|p| p.name.len() == 4 && p.name.as_bytes()[2] == b'0' + group)
        .collect()
}

pub fn operators(prop: &Prop) -> &'static str {
    if prop.name.starts_with("ae") {
        "always { eventually { F } }"
    } else {
        "eventually { always { F } }"
    }
}

/// A1, the twin in one run: the writings of one step formula have one verdict
/// for each instance.
pub fn binder_twins(cell: &Cell, form: &BinderForm, run: &Run, stats: &Stats) -> Vec<Problem> {
    let mut out = Vec::new();
    if run.failed.is_some() {
        return out;
    }
    let project = &form.project;
    let tag = format!("A1 {} {}", run.engine, project.label);
    for group in 0..3 {
        let members = writings(cell, group);
        if members.len() < 2 {
            continue;
        }
        for path in &project.paths {
            let classes: Vec<Class> = members
                .iter()
                .map(|p| run.group(project, &[job_name(path, &p.name)]))
                .collect();
            if classes.iter().any(Class::unknown) {
                stats.add(&format!("{tag}: no verdict: unknown or timeout"), 1);
                continue;
            }
            if classes.iter().all(|c| *c == classes[0]) {
                let what = match classes[0] {
                    Class::Good => "formulas compared: each writing holds",
                    Class::Bad => "formulas compared: each writing fails",
                    _ => "formulas with one answer that is no verdict",
                };
                stats.add(&format!("{tag}: {what}"), 1);
                continue;
            }
            stats.add(&format!("{tag}: formulas compared: the writings differ"), 1);
            let verdicts: Vec<String> = members
                .iter()
                .zip(&classes)
                .map(|(p, class)| {
                    let which = (p.name.as_bytes()[3] - b'a') as usize;
                    format!("{} {}", WRITINGS[which], class.text())
                })
                .collect();
            let texts: Vec<String> = members.iter().map(|p| format!("{:?}", p.kind)).collect();
            out.push(problem(
                format!("{tag}: {}: {}", operators(members[0]), verdicts.join(", ")),
                format!("instance `{path}`\n{}\n{}", texts.join("\n"), show(run)),
            ));
        }
    }
    out
}

/// A1, by construction: the jobs of an instance that never moves.
pub fn binder_stuck(cell: &Cell, form: &BinderForm, run: &Run, stats: &Stats) -> Vec<Problem> {
    let mut out = Vec::new();
    if run.failed.is_some() {
        return out;
    }
    let project = &form.project;
    let tag = format!("A1 {} {}", run.engine, project.label);
    for (_, prop) in cell.live_props().filter(|(_, p)| p.name.len() == 4) {
        let ae = prop.name.starts_with("ae");
        let wanted = if ae { Class::Bad } else { Class::Good };
        for path in &form.stuck {
            let name = job_name(path, &prop.name);
            let got = run.group(project, std::slice::from_ref(&name));
            if !got.decided() {
                stats.add(&format!("{tag}: never moves: {}", got.text()), 1);
                continue;
            }
            stats.add(&format!("{tag}: jobs of an instance that never moves"), 1);
            if got != wanted {
                out.push(problem(
                    format!(
                        "{tag}: `{}` of an instance that never moves {}",
                        operators(prop),
                        got.text()
                    ),
                    format!("{name}\n{:?}\n{}", prop.kind, show(run)),
                ));
            }
        }
        if form.stuck_indexes.is_empty() {
            continue;
        }
        // The indexed instance: one index moves and the others never do.
        let name = job_name(&project.paths[0], &prop.name);
        for job in run.jobs_named(&name, project.scenario.as_deref(), project.empty.as_deref()) {
            let got = class_of(&job.actual);
            if !got.decided() {
                continue;
            }
            stats.add(&format!("{tag}: jobs with an index that never moves"), 1);
            let stuck = job
                .index
                .as_ref()
                .is_some_and(|index| form.stuck_indexes.contains(index));
            let broken = if ae {
                got == Class::Good
            } else {
                got == Class::Bad && stuck
            };
            if broken {
                out.push(problem(
                    format!(
                        "{tag}: `{}` with an index that never moves: {}",
                        operators(prop),
                        if ae {
                            "the job holds"
                        } else {
                            "the job fails at that index"
                        }
                    ),
                    format!("{}\n{:?}\n{}", job.property, prop.kind, show(run)),
                ));
            }
        }
    }
    out
}

/// A2: the jobs of two writings are the same set (name and scenario).
pub fn same_jobs(one: (&Project, &Run), split: (&Project, &Run), stats: &Stats) -> Vec<Problem> {
    let (op, or) = one;
    let (sp, sr) = split;
    let mut out = Vec::new();
    if or.failed.is_some() || sr.failed.is_some() {
        return out;
    }
    let tag = format!("A2 {} {}", sr.engine, sp.label);
    let names = |run: &Run| {
        let mut names: Vec<(String, String)> = run
            .jobs
            .iter()
            .filter(|job| job.property != "<structural>")
            .map(|job| (job.shown.clone(), job.scenario.clone()))
            .collect();
        names.sort();
        names.dedup();
        names
    };
    let (left, right) = (names(or), names(sr));
    stats.add(&format!("{tag}: job lists compared"), 1);
    let extra: Vec<&(String, String)> = right.iter().filter(|n| !left.contains(n)).collect();
    let lost: Vec<&(String, String)> = left.iter().filter(|n| !right.contains(n)).collect();
    let detail = || format!("{}\n{}", show(or), show(sr));
    if !extra.is_empty() {
        let bare = extra.iter().any(|(name, _)| !name.contains('.'));
        out.push(problem(
            format!(
                "{tag}: a job that {} does not have{}",
                op.label,
                if bare {
                    " (a job with no instance)"
                } else {
                    ""
                }
            ),
            format!("{extra:?}\n{}", detail()),
        ));
    }
    if !lost.is_empty() {
        out.push(problem(
            format!("{tag}: a job of {} is missing", op.label),
            format!("{lost:?}\n{}", detail()),
        ));
    }
    out
}

/// A3: the jobs of the assert against the jobs of its invariant twin.
pub fn assert_twin(project: &Project, free: bool, run: &Run, stats: &Stats) -> Vec<Problem> {
    if run.failed.is_some() {
        return Vec::new();
    }
    let tag = format!("A3 {} {}", run.engine, project.label);
    let assert = run.group(project, &project.job_names(ASSERT));
    let twin = run.group(project, &project.job_names(ASSERT_TWIN));
    if !assert.decided() || !twin.decided() {
        stats.add(
            &format!(
                "{tag}: no verdict: assert {}, twin {}",
                assert.text(),
                twin.text()
            ),
            1,
        );
        return Vec::new();
    }
    let rule = if free { "free entry" } else { "linked entry" };
    stats.add(
        &format!(
            "{tag}: {rule}: asserts compared: the assert {}",
            assert.text()
        ),
        1,
    );
    let broken = if free {
        assert != twin
    } else {
        assert == Class::Bad && twin != Class::Bad
    };
    if !broken {
        return Vec::new();
    }
    vec![problem(
        format!(
            "{tag}: {rule}: the assert {}, its invariant twin {}",
            assert.text(),
            twin.text()
        ),
        show(run),
    )]
}

/// A4: `index_results` of each reach job of the indexed instance against the
/// plain instance of each index in the twin by hand.
pub fn index_results(
    cell: &Cell,
    shape: &Shape,
    indexed: (&Project, &Run),
    hand: (&Project, &Run),
    stats: &Stats,
) -> Vec<Problem> {
    let (ip, ir) = indexed;
    let (hp, hr) = hand;
    let mut out = Vec::new();
    if ir.failed.is_some() || hr.failed.is_some() {
        return out;
    }
    let tag = format!("A4 {}", ir.engine);
    let mut elems = shape.dom.elems();
    elems.sort();
    let text = |value: &serde_json::Value| value.as_str().unwrap_or("").to_string();
    for job in ir.report["jobs"].as_array().into_iter().flatten() {
        let property = text(&job["property"]);
        let scenario = text(&job["scenario"]);
        let (shown, named) = strip_index(&property);
        let Some(prop) = shown.strip_prefix("cs.") else {
            continue;
        };
        let reach = cell
            .live_props()
            .any(|(_, p)| p.name == prop && p.class() == "reach");
        let other_scenario = ip.scenario.as_ref().is_some_and(|s| *s != scenario);
        if !reach || other_scenario {
            continue;
        }
        let detail = || format!("{property} [{scenario}]\n{}\n{}", show(ir), show(hr));
        let Some(results) = job["index_results"].as_array() else {
            // The form of the report: the field is absent when no
            // index has a result to show: one bounded miss or one stop for each
            // index (Z3: BoundedUnreachable at each index).
            let twins: Vec<String> = hp
                .paths
                .iter()
                .filter_map(|path| {
                    let name = job_name(path, prop);
                    let mut jobs = hr.jobs_named(&name, hp.scenario.as_deref(), None);
                    jobs.next().map(|twin| twin.actual.clone())
                })
                .collect();
            let one_miss = twins.len() == hp.paths.len()
                && twins.iter().all(|actual| *actual == twins[0])
                && !matches!(twins[0].as_str(), "Witness" | "Unreachable");
            if one_miss {
                stats.add(
                    &format!("{tag}: no index_results: {} at each index", twins[0]),
                    1,
                );
                continue;
            }
            out.push(problem(
                format!("{tag}: a reach job of an indexed instance has no index_results"),
                detail(),
            ));
            continue;
        };
        stats.add(&format!("{tag}: reach jobs with index_results"), 1);
        let mut indexes: Vec<String> = results
            .iter()
            .map(|r| strip_index(&text(&r["property"])).1.unwrap_or_default())
            .collect();
        indexes.sort();
        if indexes != elems {
            out.push(problem(
                format!("{tag}: index_results has not one entry per index"),
                format!("{indexes:?} against {elems:?}\n{}", detail()),
            ));
            continue;
        }
        let mut each = true;
        let mut named_fails = false;
        for result in results {
            let index = strip_index(&text(&result["property"]))
                .1
                .unwrap_or_default();
            let got = class_of(&text(&result["actual"]));
            each &= got == Class::Good;
            named_fails |= got == Class::Bad && named.as_ref() == Some(&index);
            let Some(at) = hp.indexes.iter().position(|i| *i == index) else {
                continue;
            };
            let name = job_name(&hp.paths[at], prop);
            let twin = hr.group(hp, std::slice::from_ref(&name));
            if !got.decided() || !twin.decided() {
                stats.add(&format!("{tag}: an index result with no verdict"), 1);
                continue;
            }
            stats.add(&format!("{tag}: index results compared"), 1);
            if got != twin {
                out.push(problem(
                    format!(
                        "{tag}: an index result {}, the plain instance of the index {}",
                        got.text(),
                        twin.text()
                    ),
                    format!("index {index} against {name}\n{}", detail()),
                ));
            }
        }
        // The job: a Witness when each index has one; else it names an index with none.
        let whole = class_of(&text(&job["actual"]));
        let broken = match whole {
            Class::Good => !each,
            Class::Bad => each || !named_fails,
            _ => false,
        };
        if broken {
            out.push(problem(
                format!(
                    "{tag}: the job {} and its index_results say another thing",
                    whole.text()
                ),
                detail(),
            ));
        }
    }
    out
}
