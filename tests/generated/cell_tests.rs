//! The instance tests: one check per oracle group, the seed loop and the
//! minimizer around it. A check builds the forms of one cell, runs them and
//! returns what broke a rule.

use std::path::Path;

use crate::generated::{
    cell_forms::{self, Kind, Project, Shape, build},
    cell_min,
    cell_oracles::{self, Problem},
    cell_run::*,
    cells::{self, Cell},
    harness::*,
};

/// A broken rule with the files and the commands that show it.
pub struct Found {
    pub form: String,
    pub signature: String,
    pub detail: String,
    pub files: Vec<(String, String)>,
    pub command: String,
}

/// One check: the cell, the shape of the entry, a work folder, the engines.
pub type Check = dyn Fn(&Config, &Cell, &Shape, &Path, &[String], &Stats) -> Vec<Found> + Sync;

/// The files of each project under a folder with its label, and the commands.
pub fn found(problems: Vec<Problem>, projects: &[&Project], runs: &[&Run]) -> Vec<Found> {
    let mut files = Vec::new();
    for project in projects {
        for (path, text) in &project.files {
            files.push((format!("{}/{path}", project.label), text.clone()));
        }
    }
    let command = projects
        .iter()
        .zip(runs)
        .map(|(project, run)| format!("(in {}/) {}", project.label, run.command))
        .collect::<Vec<_>>()
        .join("\n");
    let form = projects
        .iter()
        .map(|p| p.label.clone())
        .collect::<Vec<_>>()
        .join("-");
    problems
        .into_iter()
        .map(|p| Found {
            form: form.clone(),
            signature: p.signature,
            detail: p.detail,
            files: files.clone(),
            command: command.clone(),
        })
        .collect()
}

/// Native, and the engines of `TALIA_GEN_ENGINES` that these tests use.
pub fn engines(cfg: &Config) -> Vec<String> {
    let mut out = vec!["native".to_string()];
    for engine in ["tlc", "symbolic"] {
        if cfg.engines.iter().any(|e| e == engine) {
            out.push(engine.to_string());
        }
    }
    out
}

/// The cell and the entry shape of a seed. Each fourth seed names the file of
/// the cell like one of its declarations.
pub fn case(seed: u64, linked: bool) -> (Cell, Shape) {
    let mut cell = cells::generate(seed);
    let shape = cell_forms::plan(seed, &cell, linked);
    if seed % 4 == 3 {
        cell = cell_forms::clash_file(seed, &cell);
    }
    (cell, shape)
}

pub fn run_seed(
    cfg: &Config,
    seed: u64,
    linked: bool,
    check: &Check,
    stats: &Stats,
    findings: &Findings,
    started: std::time::Instant,
) {
    let (cell, shape) = case(seed, linked);
    let dir = cfg.work.join(format!("seed{seed}"));
    let all = check(cfg, &cell, &shape, &dir, &engines(cfg), stats);
    stats.add("models", 1);
    for f in all {
        eprintln!(
            "found by seed {seed} after {:.0}s: {}",
            started.elapsed().as_secs_f64(),
            f.signature
        );
        findings.add(
            cfg,
            Finding {
                seed,
                form: f.form,
                signature: f.signature,
                detail: f.detail,
                files: f.files,
                base: vec![],
                command: f.command,
                extra: vec![],
            },
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// The engine that a signature names (`O1 tlc: ...`), else native.
fn engine_of(signature: &str) -> String {
    for engine in ["tlc", "symbolic", "parity"] {
        if signature.split([' ', ':']).any(|word| word == engine) {
            return engine.to_string();
        }
    }
    "native".into()
}

pub fn minimize_finding(
    cfg: &Config,
    findings: &Findings,
    index: usize,
    linked: bool,
    check: &Check,
) -> Option<(Vec<(String, String)>, String)> {
    let (seed, signature) = findings.with(index, |f| (f.seed, f.signature.clone()));
    let (cell, shape) = case(seed, linked);
    let dir = cfg.work.join(format!("minimize-{index}"));
    let mut engines = vec!["native".to_string()];
    let engine = engine_of(&signature);
    if engine != "native" {
        engines.push(engine);
    }
    let quiet = Stats::default();
    let fails = |c: &Cell, s: &Shape| {
        check(cfg, c, s, &dir, &engines, &quiet)
            .iter()
            .any(|f| f.signature == signature)
    };
    let result = cell_min::minimize(&cell, &shape, &fails, cfg.minimize_budget);
    let again = check(cfg, &result.cell, &result.shape, &dir, &engines, &quiet);
    let _ = std::fs::remove_dir_all(&dir);
    let hit = again.into_iter().find(|f| f.signature == signature)?;
    Some((
        hit.files,
        format!(
            "{} edits kept of {} tried in {:.0}s; commands:\n{}\n{}",
            result.kept, result.tries, result.secs, hit.command, hit.detail
        ),
    ))
}

/// O1 and O7: the indexed instance against the twin by hand, on each engine;
/// then the same entry with no name clash (the verdicts must not change).
pub fn check_twins(
    cfg: &Config,
    cell: &Cell,
    shape: &Shape,
    dir: &Path,
    engines: &[String],
    stats: &Stats,
) -> Vec<Found> {
    let mut out = Vec::new();
    let indexed = build(cell, &shape.with(Kind::Indexed));
    let hand = build(cell, &shape.with(Kind::Hand));
    let mut native = None;
    for engine in engines {
        let ir = run_project(cfg, &dir.join("indexed"), &indexed, engine);
        let hr = run_project(cfg, &dir.join("hand"), &hand, engine);
        let mut problems = cell_oracles::run_problems(&indexed, &ir, stats);
        problems.extend(cell_oracles::run_problems(&hand, &hr, stats));
        problems.extend(cell_oracles::twins(
            cell,
            (&indexed, &ir),
            (&hand, &hr),
            stats,
        ));
        out.extend(found(problems, &[&indexed, &hand], &[&ir, &hr]));
        if engine == "native" {
            native = Some(ir);
        }
    }
    if let (Some(ir), true) = (native, !shape.clash.is_empty() || cell.file != "cell") {
        let mut plain_cell = cell.clone();
        plain_cell.file = "cell".into();
        let mut plain_shape = shape.with(Kind::Indexed);
        plain_shape.clash.clear();
        let mut plain = build(&plain_cell, &plain_shape);
        plain.label = "noclash".into();
        let pr = run_project(cfg, &dir.join("noclash"), &plain, "native");
        let problems = cell_oracles::twins(cell, (&indexed, &ir), (&plain, &pr), stats);
        out.extend(found(problems, &[&indexed, &plain], &[&ir, &pr]));
    }
    out
}

/// O2: a plain form and the indexed form against the cell alone on native.
pub fn check_follows(
    cfg: &Config,
    cell: &Cell,
    shape: &Shape,
    dir: &Path,
    engines: &[String],
    stats: &Stats,
) -> Vec<Found> {
    let mut out = Vec::new();
    let alone = build(cell, &shape.with(Kind::Alone));
    let ar = run_project(cfg, &dir.join("alone"), &alone, "native");
    out.extend(found(
        cell_oracles::run_problems(&alone, &ar, stats),
        &[&alone],
        &[&ar],
    ));
    let plain = if shape.dom.size() == 1 { 1 } else { 2 };
    for kind in [Kind::Plain(plain), Kind::Indexed] {
        let form = build(cell, &shape.with(kind));
        for engine in engines {
            let fr = run_project(cfg, &dir.join(&form.label), &form, engine);
            let mut problems = cell_oracles::run_problems(&form, &fr, stats);
            problems.extend(cell_oracles::follows(
                cell,
                (&alone, &ar),
                (&form, &fr),
                &shape.link,
                stats,
            ));
            out.extend(found(problems, &[&alone, &form], &[&ar, &fr]));
        }
    }
    out
}

/// O3: each form on native (and on TLC): no declared property is silent.
pub fn check_silent(
    cfg: &Config,
    cell: &Cell,
    shape: &Shape,
    dir: &Path,
    engines: &[String],
    stats: &Stats,
) -> Vec<Found> {
    let mut out = Vec::new();
    // Each form on native; three forms of the seed on TLC too.
    let on_tlc: Vec<String> = crate::generated::cell_tests2::some_forms(cell, shape)
        .into_iter()
        .map(|form| form.label)
        .collect();
    for form in &crate::generated::cell_tests2::all_forms(cell, shape) {
        for engine in engines.iter().filter(|e| *e != "symbolic") {
            if engine == "tlc" && !on_tlc.contains(&form.label) {
                continue;
            }
            let run = run_project(cfg, &dir.join(&form.label), form, engine);
            let mut problems = cell_oracles::run_problems(form, &run, stats);
            problems.extend(cell_oracles::silent(cell, form, &run, stats));
            out.extend(found(problems, &[form], &[&run]));
        }
    }
    out
}
