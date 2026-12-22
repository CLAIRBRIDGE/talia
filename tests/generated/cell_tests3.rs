//! The checks of the third group of instance tests (`cell_oracles3.rs` has the
//! oracles): the binder writings, the `use` writings, the assert against its
//! invariant twin, and the reach of an indexed instance.

use std::path::Path;

use crate::generated::{
    cell_forms::{Kind, Shape, build},
    cell_forms3::*,
    cell_oracles,
    cell_oracles3::*,
    cell_run::*,
    cell_tests::{Found, found},
    cells::Cell,
    harness::*,
};

/// A1: each form on native; two forms of the seed (never the cell alone) on
/// TLC and Z3: TLC starts one process per temporal job.
pub fn check_binders(
    cfg: &Config,
    cell: &Cell,
    shape: &Shape,
    dir: &Path,
    engines: &[String],
    stats: &Stats,
) -> Vec<Found> {
    let cell = &binder_cell(cell);
    let forms = binder_forms(cell, shape);
    let rest = forms.len() - 1;
    let first = 1 + (key(cell) as usize) % rest;
    let second = 1 + (first + 2) % rest;
    let mut out = Vec::new();
    let mut alone = None;
    for (at, form) in forms.iter().enumerate() {
        let project = &form.project;
        for engine in engines {
            if engine != "native" && at != first && at != second {
                continue;
            }
            let run = run_project(cfg, &dir.join(&project.label), project, engine);
            let mut problems = cell_oracles::run_problems(project, &run, stats);
            if let Some(alone) = &alone {
                let tag = format!("A1 {engine} {}", project.label);
                problems.extend(refused(&tag, &run, alone));
            }
            problems.extend(binder_twins(cell, form, &run, stats));
            problems.extend(binder_stuck(cell, form, &run, stats));
            out.extend(found(problems, &[project], &[&run]));
            if at == 0 && engine == "native" {
                alone = Some(run);
            }
        }
    }
    out
}

/// A2: two plain instances and the indexed instance of the module `mid`, in
/// one file and in the three `use` writings. Each on native; one kind and one
/// writing of the seed on TLC and Z3.
pub fn check_uses(
    cfg: &Config,
    cell: &Cell,
    shape: &Shape,
    dir: &Path,
    engines: &[String],
    stats: &Stats,
) -> Vec<Found> {
    let cell = &use_cell(cell);
    let k = key(cell);
    // One seed in four keeps the `step` of the cell in `base.tal`.
    let step = k.is_multiple_of(4);
    let mut out = Vec::new();
    for (at, kind) in [Kind::Plain(2), Kind::Indexed].into_iter().enumerate() {
        let (one, split) = use_forms(cell, shape, kind, step);
        for engine in engines {
            if engine != "native" && at as u64 != (k / 4) % 2 {
                continue;
            }
            let or = run_project(cfg, &dir.join(&one.label), &one, engine);
            let problems = cell_oracles::run_problems(&one, &or, stats);
            out.extend(found(problems, &[&one], &[&or]));
            for (which, form) in split.iter().enumerate() {
                if engine != "native" && which as u64 != (k / 8) % 3 {
                    continue;
                }
                let sr = run_project(cfg, &dir.join(&form.label), form, engine);
                let mut problems = cell_oracles::run_problems(form, &sr, stats);
                problems.extend(cell_oracles::twins(cell, (&one, &or), (form, &sr), stats));
                problems.extend(same_jobs((&one, &or), (form, &sr), stats));
                out.extend(found(problems, &[&one, form], &[&or, &sr]));
            }
        }
    }
    out
}

/// A3: two plain instances, the indexed instance and the nested form.
pub fn check_asserts(
    cfg: &Config,
    cell: &Cell,
    shape: &Shape,
    dir: &Path,
    engines: &[String],
    stats: &Stats,
) -> Vec<Found> {
    let cell = &assert_cell(cell);
    let alone = build(cell, &shape.with(Kind::Alone));
    let ar = run_project(cfg, &dir.join("alone"), &alone, "native");
    let mut out = Vec::new();
    for (form, free) in assert_forms(cell, shape) {
        for engine in engines {
            let run = run_project(cfg, &dir.join(&form.label), &form, engine);
            let mut problems = cell_oracles::run_problems(&form, &run, stats);
            let tag = format!("A3 {engine} {}", form.label);
            problems.extend(refused(&tag, &run, &ar));
            problems.extend(cell_oracles::silent(cell, &form, &run, stats));
            problems.extend(assert_twin(&form, free, &run, stats));
            out.extend(found(problems, &[&form], &[&run]));
        }
    }
    out
}

/// A4: the indexed instance against the twin by hand on each engine.
pub fn check_reach(
    cfg: &Config,
    cell: &Cell,
    shape: &Shape,
    dir: &Path,
    engines: &[String],
    stats: &Stats,
) -> Vec<Found> {
    let cell = &reach_cell(cell);
    let indexed = build(cell, &shape.with(Kind::Indexed));
    let hand = build(cell, &shape.with(Kind::Hand));
    let mut out = Vec::new();
    for engine in engines {
        let ir = run_project(cfg, &dir.join("indexed"), &indexed, engine);
        let hr = run_project(cfg, &dir.join("hand"), &hand, engine);
        let mut problems = cell_oracles::run_problems(&indexed, &ir, stats);
        problems.extend(cell_oracles::run_problems(&hand, &hr, stats));
        let pair = ((&indexed, &ir), (&hand, &hr));
        problems.extend(cell_oracles::twins(cell, pair.0, pair.1, stats));
        problems.extend(index_results(cell, shape, pair.0, pair.1, stats));
        out.extend(found(problems, &[&indexed, &hand], &[&ir, &hr]));
    }
    out
}
