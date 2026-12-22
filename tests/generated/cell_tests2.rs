//! The checks of the second group of instance tests: the `maps` twins, the
//! nested twins, engine agreement, a shared run, the frame by construction,
//! names and places in the text report, and the record of a constraint with
//! fairness.

use std::path::Path;

use crate::generated::{
    cell_forms::{Dom, Kind, Link, Project, Shape, build},
    cell_forms2::{MapKind, mapped, more_forms, nest_plan, nested},
    cell_oracles::{self, Problem},
    cell_oracles2,
    cell_run::*,
    cell_tests::{Found, found},
    cells::{ActKind, Cell, Prop, PropKind},
    harness::*,
    rng::Rng,
};

/// O1 for two forms on each engine.
fn twin_pair(
    cfg: &Config,
    cell: &Cell,
    left: &Project,
    right: &Project,
    dir: &Path,
    engines: &[String],
    stats: &Stats,
) -> Vec<Found> {
    let mut out = Vec::new();
    for engine in engines {
        let lr = run_project(cfg, &dir.join(&left.label), left, engine);
        let rr = run_project(cfg, &dir.join(&right.label), right, engine);
        let mut problems = cell_oracles::run_problems(left, &lr, stats);
        problems.extend(cell_oracles::run_problems(right, &rr, stats));
        problems.extend(cell_oracles::twins(cell, (left, &lr), (right, &rr), stats));
        out.extend(found(problems, &[left, right], &[&lr, &rr]));
    }
    out
}

/// O1 under `maps`: the indexed form against one instance per index, and the
/// one instance over a copy of the cell against the cell alone (the mapping is
/// the identity, so the entry is the cell; Lean `P5_mapped`).
pub fn check_mapped_twins(
    cfg: &Config,
    cell: &Cell,
    shape: &Shape,
    dir: &Path,
    engines: &[String],
    stats: &Stats,
) -> Vec<Found> {
    let indexed = mapped(cell, shape, MapKind::Indexed, true);
    let hand = mapped(cell, shape, MapKind::Hand, true);
    let mut out = twin_pair(cfg, cell, &indexed, &hand, dir, engines, stats);
    let one = mapped(cell, shape, MapKind::One, true);
    let alone = build(cell, &shape.with(Kind::Alone));
    out.extend(twin_pair(cfg, cell, &one, &alone, dir, engines, stats));
    out
}

/// O1 for a cell inside an outer module against the flat twin.
pub fn check_nested_twins(
    cfg: &Config,
    cell: &Cell,
    shape: &Shape,
    dir: &Path,
    engines: &[String],
    stats: &Stats,
) -> Vec<Found> {
    let (inner, top) = nest_plan(cell);
    let (nest, flat) = nested(cell, shape, inner, top);
    stats.add(
        &format!(
            "nested forms: {inner:?} inside {}",
            if top { "os[i]" } else { "a" }
        ),
        1,
    );
    twin_pair(cfg, cell, &nest, &flat, dir, engines, stats)
}

/// The cell alone, the indexed form, and one more form that the cell picks:
/// a TLC run starts one process per job, so the engine checks read three
/// forms of a seed, not eight.
pub fn some_forms(cell: &Cell, shape: &Shape) -> Vec<Project> {
    let mut rest = all_forms(cell, shape);
    let alone = rest.remove(0);
    let indexed = rest.remove(1);
    let key = cell.props.len() + cell.actions.len() + cell.top as usize;
    let pick = rest.remove(key % rest.len());
    vec![alone, indexed, pick]
}

pub fn all_forms(cell: &Cell, shape: &Shape) -> Vec<Project> {
    let mut forms = Vec::new();
    for kind in [Kind::Alone, Kind::Plain(2), Kind::Indexed, Kind::Hand] {
        forms.push(build(cell, &shape.with(kind)));
    }
    forms.extend(more_forms(cell, shape));
    forms
}

/// O4: each form with `--engine parity`, and Z3 against the native jobs.
pub fn check_engines(
    cfg: &Config,
    cell: &Cell,
    shape: &Shape,
    dir: &Path,
    engines: &[String],
    stats: &Stats,
) -> Vec<Found> {
    let mut out = Vec::new();
    let tlc = engines.iter().any(|e| e == "tlc");
    for form in some_forms(cell, shape) {
        let first = if tlc { "parity" } else { "native" };
        let run = run_project(cfg, &dir.join(&form.label), &form, first);
        let mut problems = cell_oracles::run_problems(&form, &run, stats);
        if tlc {
            problems.extend(cell_oracles2::parity(cell, &form, &run, stats));
        }
        out.extend(found(problems, &[&form], &[&run]));
        if engines.iter().any(|e| e == "symbolic") {
            let native = run.only("native");
            let sym = run_project(cfg, &dir.join(&form.label), &form, "symbolic");
            let problems = cell_oracles2::bounded(cell, &form, &native, &sym, stats);
            out.extend(found(problems, &[&form], &[&sym]));
        }
    }
    out
}

/// The cell of O5: an always-true property, a violated `always`, a holding
/// `always`, a `reach` and a step invariant, in an order that the cell fixes.
fn shared_cell(cell: &Cell) -> Cell {
    let mut rng = Rng::new(cell.props.len() as u64 * 31 + cell.top as u64 + cell.builtin as u64);
    let mut kinds = vec![
        PropKind::AlwaysTrue(rng.range(0, 2) as u8),
        PropKind::Always(0),
        PropKind::Always(cell.top + 3),
        PropKind::Reach(rng.range(0, cell.top + 1)),
        PropKind::Step(rng.range(0, 3) as u8),
    ];
    if rng.chance(0.5) {
        kinds.push(PropKind::Eventually(rng.range(1, cell.top)));
    }
    let mut out = cell.clone();
    out.props.clear();
    let mut at = 0;
    while !kinds.is_empty() {
        let kind = kinds.remove(rng.below(kinds.len()));
        out.props.push(Prop {
            name: format!("p{at}"),
            kind,
            removed: cell.props.get(at).is_some_and(|p| p.removed),
        });
        at += 1;
    }
    if out.live_props().count() == 0 {
        out.props[0].removed = false;
    }
    out
}

/// O5: each job of a run against the run of this job alone.
pub fn check_shared(
    cfg: &Config,
    cell: &Cell,
    shape: &Shape,
    dir: &Path,
    engines: &[String],
    stats: &Stats,
) -> Vec<Found> {
    let cell = &shared_cell(cell);
    let mut out = Vec::new();
    let forms = [
        build(cell, &shape.with(Kind::Alone)),
        build(cell, &shape.with(Kind::Plain(1))),
        build(cell, &shape.with(Kind::Indexed)),
        mapped(cell, shape, MapKind::One, true),
    ];
    for form in &forms {
        for engine in engines.iter().filter(|e| *e != "symbolic") {
            let full = run_project(cfg, &dir.join(&form.label), form, engine);
            out.extend(found(
                cell_oracles::run_problems(form, &full, stats),
                &[form],
                &[&full],
            ));
            for job in &full.jobs {
                if job.property == "<structural>" || job.kind == "assert" {
                    continue;
                }
                let more = ["--property".to_string(), job.shown.clone()];
                let single = run_with(cfg, &dir.join(&form.label), form, engine, &more);
                let problems = cell_oracles2::shared(cell, form, job, &single, stats);
                out.extend(found(problems, &[form], &[&single]));
            }
        }
    }
    out
}

/// The cell of O6: `inc` alone, so each step of the cell adds one to `n`, and
/// four step invariants that hold on each such step.
fn frame_cell(cell: &Cell) -> Cell {
    let mut out = cell.clone();
    out.actions.retain(|a| a.kind == ActKind::Inc);
    out.actions[0].assert = None;
    out.actions[0].removed = false;
    out.id = false;
    out.k = None;
    out.has_m = false;
    out.jump = false;
    out.props = [0u8, 2, 4, 5]
        .iter()
        .enumerate()
        .map(|(at, which)| Prop {
            name: format!("p{at}"),
            kind: PropKind::Step(*which),
            removed: cell.props.get(at).is_some_and(|p| p.removed),
        })
        .collect();
    out.props[0].removed = false;
    out
}

/// O6: the frame by construction, for two plain instances and for an indexed
/// instance with two or three indexes.
pub fn check_frame(
    cfg: &Config,
    cell: &Cell,
    shape: &Shape,
    dir: &Path,
    engines: &[String],
    stats: &Stats,
) -> Vec<Found> {
    let cell = &frame_cell(cell);
    let mut shape = shape.clone();
    shape.link = Link::default();
    if shape.dom.size() < 2 {
        shape.dom = match shape.dom {
            Dom::Range(_) => Dom::Range(2),
            Dom::Param(_, e) => Dom::Param(2, e),
            Dom::Enum(_) => Dom::Enum(2),
        };
    }
    let dom = shape.dom.text();
    let mut plain = shape.with(Kind::Plain(2));
    plain.own = vec![
        (
            "unframed".into(),
            "invariant unframed { a.n' > a.n }".into(),
        ),
        ("reads".into(), "invariant reads { a.p0 && b.p0 }".into()),
    ];
    let mut indexed = shape.with(Kind::Indexed);
    indexed.own = vec![
        (
            "unframed".into(),
            format!("invariant unframed {{ all i in {dom} {{ cs[i].n' > cs[i].n }} }}"),
        ),
        (
            "reads".into(),
            format!("invariant reads {{ all i in {dom} {{ cs[i].p0 }} }}"),
        ),
    ];
    let mut out = Vec::new();
    for form_shape in [plain, indexed] {
        let form = build(cell, &form_shape);
        let mut good: Vec<String> = cell
            .live_props()
            .flat_map(|(_, p)| form.job_names(&p.name))
            .collect();
        good.push("reads".into());
        let bad = vec!["unframed".to_string()];
        for engine in engines {
            let run = run_project(cfg, &dir.join(&form.label), &form, engine);
            let mut problems = cell_oracles::run_problems(&form, &run, stats);
            problems.extend(cell_oracles2::fixed(&form, &run, &good, &bad, stats));
            out.extend(found(problems, &[&form], &[&run]));
        }
    }
    out
}

/// O7 on the text report of the native engine: no hidden name, each place
/// whole and in a file of the project.
pub fn check_names(
    cfg: &Config,
    cell: &Cell,
    shape: &Shape,
    dir: &Path,
    _engines: &[String],
    stats: &Stats,
) -> Vec<Found> {
    let mut out = Vec::new();
    for form in all_forms(cell, shape) {
        let (text, command) = run_text(cfg, &dir.join(&form.label), &form);
        stats.add("O7 text reports read", 1);
        let mut problems = Vec::new();
        if let Some(name) = hidden_name(&text) {
            problems.push(Problem {
                signature: format!("O7 text {}: a hidden name in the report", form.label),
                detail: format!("{name}\n{command}\n{text}"),
            });
        }
        if let Some(place) = bad_place(&text, &form) {
            problems.push(Problem {
                signature: format!(
                    "O7 text {}: a place is cut or names no file of the project",
                    form.label
                ),
                detail: format!("{place}\n{command}\n{text}"),
            });
        }
        let run = run_project(cfg, &dir.join(&form.label), &form, "native");
        problems.extend(cell_oracles::run_problems(&form, &run, stats));
        problems.extend(cell_oracles::name_problems(&form, &run));
        out.extend(found(problems, &[&form], &[&run]));
    }
    out
}

/// O8, a record and no verdict (the rule is not decided): a spec
/// with `constraint`, `fair` and temporal properties. The probe `eventually {
/// n >= 99 }` is false in each behaviour, so when it HOLDS the search found no
/// fair behaviour inside the constraint, and each temporal job that holds
/// beside it holds for no behaviour. Each case is written to `records.txt`.
pub fn check_constraint(
    cfg: &Config,
    cell: &Cell,
    shape: &Shape,
    dir: &Path,
    engines: &[String],
    stats: &Stats,
) -> Vec<Found> {
    let mut cell = cell.clone();
    cell.fair = cell.actions.iter().map(|a| a.kind.clone()).collect();
    cell.props.push(Prop {
        name: "probe".into(),
        kind: PropKind::Eventually(99),
        removed: false,
    });
    let cut = 1 + (cell.props.len() as i64 % cell.top);
    let mut shape = shape.clone();
    shape.link = Link::default();
    shape.spec_lines = vec!["constraint low".into()];
    let dom = shape.dom.text();
    let mut forms = Vec::new();
    let mut alone = build(&cell, &shape.with(Kind::Alone));
    alone.files[0].1 = alone.files[0].1.replace(
        "\nspec main {\n",
        &format!("\nderived low = n < {cut}\n\nspec main {{\n  constraint low\n"),
    );
    forms.push(alone);
    let mut plain = shape.with(Kind::Plain(1));
    plain.own = vec![("low".into(), format!("derived low = a.n < {cut}"))];
    forms.push(build(&cell, &plain));
    let mut indexed = shape.with(Kind::Indexed);
    indexed.own = vec![(
        "low".into(),
        format!("derived low = all i in {dom} {{ cs[i].n < {cut} }}"),
    )];
    forms.push(build(&cell, &indexed));
    let mut out = Vec::new();
    for form in &forms {
        for engine in engines.iter().filter(|e| *e != "symbolic") {
            let run = run_project(cfg, &dir.join(&form.label), form, engine);
            out.extend(found(
                cell_oracles::run_problems(form, &run, stats),
                &[form],
                &[&run],
            ));
            if run.failed.is_some() {
                continue;
            }
            stats.add(&format!("O8 {engine} {}: runs", form.label), 1);
            if run.group(form, &form.job_names("probe")) != Class::Good {
                continue;
            }
            stats.add(
                &format!(
                    "O8 {engine} {}: the probe holds (no fair behaviour)",
                    form.label
                ),
                1,
            );
            let vacuous: Vec<String> = cell
                .live_props()
                .filter(|(_, p)| p.class() == "temporal" && !p.always_true() && p.name != "probe")
                .filter(|(_, p)| run.group(form, &form.job_names(&p.name)) == Class::Good)
                .map(|(_, p)| p.name.clone())
                .collect();
            if vacuous.is_empty() {
                continue;
            }
            stats.add(
                &format!(
                    "O8 {engine} {}: temporal jobs that hold for no behaviour",
                    form.label
                ),
                vacuous.len() as u64,
            );
            let seed = dir.file_name().and_then(|n| n.to_str()).unwrap_or("seed");
            let target = cfg
                .out
                .join("records")
                .join(format!("{seed}-{}-{engine}", form.label));
            write_files(&target, &form.files);
            let line = format!(
                "holds for no behaviour: {seed} {} {engine}: {vacuous:?}; {}\n",
                form.label, run.command
            );
            let _ = std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(cfg.out.join("records.txt"))
                .and_then(|mut file| std::io::Write::write_all(&mut file, line.as_bytes()));
        }
    }
    out
}

/// O9, the temporal read (Lean `TemporalRead.angle_needs_change`): `T =
/// always { eventually { P } }` reads a step invariant P as "the instance
/// changed, and P". Two plain instances; the entry steps `a` for ever (fair
/// `inc` and `reset`) and never steps `b`: `b.T` fails for each P, and `a.T`
/// holds for `P = n' != n`.
pub fn check_temporal_read(
    cfg: &Config,
    cell: &Cell,
    shape: &Shape,
    dir: &Path,
    engines: &[String],
    stats: &Stats,
) -> Vec<Found> {
    let mut cell = frame_cell(cell);
    let mut reset = cell.actions[0].clone();
    reset.kind = ActKind::Reset;
    cell.actions.push(reset);
    for (prop, which) in cell.props.iter_mut().zip([6u8, 1, 0, 7]) {
        prop.kind = PropKind::Step(which);
    }
    let mut shape = shape.with(Kind::Plain(2));
    shape.link = Link {
        guard: Some(0),
        ..Link::default()
    };
    shape.spec_lines = vec!["fair a.inc".into(), "fair a.reset".into()];
    let mut form = build(&cell, &shape);
    let mut reads = Vec::new();
    for (_, prop) in cell.live_props() {
        let name = prop.name.replace('p', "t");
        form.files[1].1.push_str(&format!(
            "\ntemporal {name} {{ always {{ eventually {{ {} }} }} }}\n",
            prop.name
        ));
        reads.push(name);
    }
    let mut out = Vec::new();
    for engine in engines {
        let run = run_project(cfg, &dir.join(&form.label), &form, engine);
        let mut problems = cell_oracles::run_problems(&form, &run, stats);
        if run.failed.is_none() {
            let mut wanted = vec![("a.t0".to_string(), Class::Good, "moves for ever")];
            for name in &reads {
                wanted.push((format!("b.{name}"), Class::Bad, "never moves"));
            }
            for (name, class, what) in wanted {
                let got = run.group(&form, std::slice::from_ref(&name));
                if !got.decided() {
                    stats.add(&format!("O9 {engine}: no verdict ({})", got.text()), 1);
                    continue;
                }
                stats.add(&format!("O9 {engine}: jobs compared"), 1);
                if got != class {
                    problems.push(Problem {
                        signature: format!(
                            "O9 {engine}: `always {{ eventually {{ P }} }}` of an instance that {what} {}",
                            got.text()
                        ),
                        detail: format!("{name}\n{}", run.command),
                    });
                }
            }
        }
        out.extend(found(problems, &[&form], &[&run]));
    }
    out
}
