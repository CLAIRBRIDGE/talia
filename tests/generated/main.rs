//! Generated tests. Every test that runs the compiler on
//! many inputs is `#[ignore]`, so the normal suite stays fast. Run them on the
//! VM with `scripts/testing/generated_tests.sh`, or one at a time:
//!
//! ```sh
//! TALIA_GEN_SEEDS=0..200 cargo test --release --test it generated::rewrite_forms_agree -- --ignored --nocapture
//! ```
//!
//! See tests/README.md, "Generated tests", for the knobs.

mod breach;
mod cell_corpus;
mod cell_forms;
mod cell_forms2;
mod cell_forms3;
mod cell_min;
mod cell_oracles;
mod cell_oracles2;
mod cell_oracles3;
mod cell_ref;
mod cell_run;
mod cell_tests;
mod cell_tests2;
mod cell_tests3;
mod cells;
mod corpus;
mod engines;
mod error_forms;
mod error_rows;
mod error_run;
mod error_table;
mod forms;
mod fuzz;
mod generator;
mod harness;
mod minimize;
mod model;
mod printer;
mod rewrite;
mod rng;
mod seeds;

use std::{path::Path, sync::Mutex, time::Instant};

use harness::*;

/// Fast and in the normal suite: the generator is deterministic and every
/// form of a few seeds parses.
#[test]
fn generated_models_are_deterministic_and_parse() {
    for seed in 0..4 {
        let first = generator::generate(seed);
        let second = generator::generate(seed);
        for form in forms::forms_for(seed) {
            let a = printer::render(&form.apply(&first), form.layout);
            let b = printer::render(&form.apply(&second), form.layout);
            assert_eq!(a.len(), b.len());
            for (x, y) in a.iter().zip(&b) {
                assert_eq!(x.text, y.text, "seed {seed} form {}", form.name());
                if let Err(error) = talia::parser::parse_module(&x.path, &x.text) {
                    panic!(
                        "seed {seed} form {} file {}: {error}\n{}",
                        form.name(),
                        x.path,
                        x.text
                    );
                }
            }
        }
        // The cell generator of the instance tests: each form prints the same
        // text twice and parses.
        for linked in [false, true] {
            let (cell, shape) = cell_tests::case(seed + 3, linked);
            let forms = cell_tests2::all_forms(&cell, &shape);
            let (again, _) = cell_tests::case(seed + 3, linked);
            assert_eq!(cell.text(), again.text(), "seed {seed}");
            for form in forms {
                for (path, text) in &form.files {
                    if let Err(error) = talia::parser::parse_module(path, text) {
                        panic!(
                            "seed {seed} form {} file {path}: {error}\n{text}",
                            form.label
                        );
                    }
                }
            }
        }
    }
}

/// In the normal suite: replays the findings corpus cases that need no
/// engine (crash fuzzing, and both rewrite tests through native). An open
/// case that no longer fails, or a fixed case that fails again, fails here.
#[test]
fn corpus_native_cases() {
    corpus::run("corpus_native_cases", false);
}

/// Every corpus case, the engine cases included (each skipped without its
/// tool unless TALIA_REQUIRE_TOOLS=1). Run on a machine with many cores with
/// `scripts/testing/generated_tests.sh 0 0 corpus`.
#[test]
#[ignore]
fn corpus() {
    corpus::run("corpus", true);
}

#[test]
#[ignore]
fn rewrite_forms_agree() {
    let cfg = Config::from_env("rewrite_forms_agree", 12);
    let stats = Stats::default();
    let findings = Findings::default();
    let started = Instant::now();
    eprintln!("rewrite_forms_agree: {}", cfg.describe());
    let seeds = for_each_seed(&cfg, |seed| {
        rewrite::run_seed(&cfg, seed, &stats, &findings)
    });
    stats.add("seeds", seeds);
    finish(&cfg, &stats, &findings, started, &|index| {
        rewrite::minimize_finding(&cfg, &findings, index)
    });
}

#[test]
#[ignore]
fn rewrite_repository_models() {
    let mut cfg = Config::from_env("rewrite_repository_models", 12);
    let models = seeds::seed_models();
    if std::env::var("TALIA_GEN_SEEDS").is_err() {
        cfg.seeds = 0..models.len() as u64;
    }
    let stats = Stats::default();
    let findings = Findings::default();
    let started = Instant::now();
    eprintln!(
        "rewrite_repository_models: {} single-file models; {}",
        models.len(),
        cfg.describe()
    );
    let run = for_each_seed(&cfg, |index| {
        if let Some(model) = models.get(index as usize) {
            seeds::run_model(&cfg, index as usize, model, &stats, &findings);
        }
    });
    stats.add("models tried", run);
    finish(&cfg, &stats, &findings, started, &|_| None);
}

#[test]
#[ignore]
fn crash_fuzz() {
    let cfg = Config::from_env("crash_fuzz", 12);
    let sources = fuzz::repository_sources();
    let stats = Stats::default();
    let findings = Findings::default();
    let store = Mutex::new(Vec::new());
    let started = Instant::now();
    eprintln!(
        "crash_fuzz: {} repository sources; {}",
        sources.len(),
        cfg.describe()
    );
    let seeds = for_each_seed(&cfg, |seed| {
        fuzz::run_seed(&cfg, seed, &sources, &stats, &findings, &store)
    });
    stats.add("seeds", seeds);
    finish(&cfg, &stats, &findings, started, &|index| {
        let (signature, case) = findings.with(index, |f| {
            (f.signature.clone(), f.extra[0].parse::<usize>().unwrap())
        });
        let text = store.lock().unwrap()[case].clone();
        let (minimized, runs) = fuzz::minimize_text(&cfg, &text, &signature, index);
        Some((
            vec![("main.tal".into(), minimized)],
            format!("{runs} worker runs"),
        ))
    });
}

/// The process the crash fuzzer runs its cases in.
#[test]
#[ignore]
fn fuzz_worker() {
    if let Ok(dir) = std::env::var("TALIA_GEN_FUZZ_WORKER") {
        fuzz::worker(Path::new(&dir));
    }
}

#[test]
#[ignore]
fn engines_agree() {
    let cfg = Config::from_env("engines_agree", 6);
    let stats = Stats::default();
    let findings = Findings::default();
    let started = Instant::now();
    eprintln!(
        "engines_agree: engines {:?}, length {}, Apalache every {} seeds; {}",
        cfg.engines,
        cfg.length,
        cfg.apalache_every,
        cfg.describe()
    );
    let seeds = for_each_seed(&cfg, |seed| {
        engines::run_seed(&cfg, seed, &stats, &findings)
    });
    stats.add("seeds", seeds);
    finish(&cfg, &stats, &findings, started, &|index| {
        engines::minimize_finding(&cfg, &findings, index)
    });
}

/// One instance test: the seed loop, the summary and the minimizer.
fn instance_test(test: &'static str) {
    let (linked, check) = cell_corpus::registry(test).unwrap();
    let cfg = Config::from_env(test, 6);
    let stats = Stats::default();
    let findings = Findings::default();
    let started = Instant::now();
    eprintln!(
        "{test}: engines {:?}, binary {}; {}",
        cell_tests::engines(&cfg),
        talia_bin(),
        cfg.describe()
    );
    let seeds = for_each_seed(&cfg, |seed| {
        cell_tests::run_seed(&cfg, seed, linked(seed), check, &stats, &findings, started)
    });
    stats.add("seeds", seeds);
    finish(&cfg, &stats, &findings, started, &|index| {
        let seed = findings.with(index, |f| f.seed);
        cell_tests::minimize_finding(&cfg, &findings, index, linked(seed), check)
    });
}

/// O1 and O7: `inst cs[i in D] = cell()` gives, job by job, the verdict of the
/// same model written by hand with one plain instance per index, on native, TLC
/// and Z3; a failing job names an index whose twin fails; a name clash between
/// the entry and the cell changes no verdict.
#[test]
#[ignore]
fn instance_twins_agree() {
    instance_test("instance_twins_agree");
}

/// O2 (Lean `T2_inv`, `T3_step`, `T4_reach`, `P1_plain`, `P2_plain`,
/// `G3_of_cell`, `G4_of_cell`, `G5_to_cell`, `T5_empty`): with a free entry a
/// job of an instance has the verdict of the property for the cell alone; with
/// a linked entry only the direction of group G; an empty index set holds with
/// the mark.
#[test]
#[ignore]
fn instance_jobs_follow_the_cell() {
    instance_test("instance_jobs_follow_the_cell");
}

/// O3: each property that a module declares is
/// a job under its shown name, or a warning `not_checked_yet` names it, or a
/// `check` list leaves it out.
#[test]
#[ignore]
fn instance_properties_are_not_silent() {
    instance_test("instance_properties_are_not_silent");
}

/// O1 under `maps` (Lean `P5_mapped`): the
/// indexed instance with `maps` against one instance with `maps` per index,
/// and one instance over a copy of the cell against the cell alone.
#[test]
#[ignore]
fn mapped_twins_agree() {
    instance_test("mapped_twins_agree");
}

/// O1 for nesting: a
/// cell inside an outer module that is a plain or an indexed instance, against
/// the same cells as direct instances of the entry. The outer module declares
/// the names of the cell and of built-ins.
#[test]
#[ignore]
fn nested_twins_agree() {
    instance_test("nested_twins_agree");
}

/// O4: no "engines disagree" with `--engine parity` on
/// each form, one verdict per job on TLC and native, and the bounded verdict
/// on Z3.
#[test]
#[ignore]
fn instance_engines_agree() {
    instance_test("instance_engines_agree");
}

/// O5: a job of a run with an always-true property, a
/// violated and a holding `always`, a `reach` and a step invariant has the
/// verdict of the run with `--property NAME` alone, on native and on TLC.
#[test]
#[ignore]
fn shared_run_jobs_keep_their_verdicts() {
    instance_test("shared_run_jobs_keep_their_verdicts");
}

/// O6 (Lean `P3_plain_framed`, `P3_plain_unframed_fails`, `T3_step`,
/// `T3_unframed_fails`): the frame of a step invariant of an instance, with
/// verdicts that the construction of the cell fixes.
#[test]
#[ignore]
fn instance_frame_by_construction() {
    instance_test("instance_frame_by_construction");
}

/// O7: the text report of each form holds no
/// hidden name, and each place is whole and names a file of the project.
#[test]
#[ignore]
fn instance_reports_name_real_things() {
    instance_test("instance_reports_name_real_things");
}

/// O9 (Lean `TemporalRead.angle_needs_change`, `D22_framed_vacuous`): `always {
/// eventually { P } }` over a step invariant P of an instance fails for an
/// instance that never moves beside one that moves, and holds for the moving
/// one when `P` is `n' != n`.
#[test]
#[ignore]
fn temporal_read_of_a_stuck_instance() {
    instance_test("temporal_read_of_a_stuck_instance");
}

/// A1 (Lean `BF.pol_bind_act`): one step formula with its primed value
/// inline, bound by a `let`, in the domain of `any` / `all` and in the
/// condition of an `if` has one verdict in each form of the cell; for an
/// instance that never moves `always { eventually { F } }` fails and
/// `eventually { always { F } }` holds.
#[test]
#[ignore]
fn binder_writings_agree() {
    instance_test("binder_writings_agree");
}

/// A2: a module in one file and the
/// same module as `use base *`, `use base { names }` or `use base` over
/// `base.tal` give the same jobs with the same verdicts.
#[test]
#[ignore]
fn use_writings_agree() {
    instance_test("use_writings_agree");
}

/// A3: the assert of an action against the invariant that says the same of the
/// state before the call, under two plain instances, an indexed instance and a
/// nested one; no assert is silent.
#[test]
#[ignore]
fn assert_twins_agree() {
    instance_test("assert_twins_agree");
}

/// A4: the reach job of an indexed instance
/// against the twin by hand; `index_results` has one entry per index with the
/// verdict of the plain instance of that index.
#[test]
#[ignore]
fn indexed_reach_has_index_results() {
    instance_test("indexed_reach_has_index_results");
}

/// R (Lean `proofs/Talia/Ref/`): each job of each form of the cell
/// has the verdict of the Lean reference, which states the meaning of a module
/// under `inst` directly, with no rewrite. A job that the reference refuses is
/// counted by its reason. `TALIA_REF_BIN` names the runner. With no runner the test is
/// skipped, and with `TALIA_REQUIRE_TOOLS=1` it fails (before: it passed with "seeds not run").
#[test]
#[ignore]
fn reference_agrees() {
    if talia::test_tools::skip_without(
        "Lean reference talia-ref (TALIA_REF_BIN)",
        cell_ref::ref_bin().is_some(),
        "reference_agrees",
    ) {
        return;
    }
    instance_test("reference_agrees");
}

/// O8: a record, no verdict. Each temporal job that holds while the search
/// finds no fair behaviour inside a constraint is written to `records.txt`.
#[test]
#[ignore]
fn constraint_with_fairness_records() {
    instance_test("constraint_with_fairness_records");
}

/// The findings corpus of the instance tests (`corpus/instances/`): an open
/// case still shows its signature, a fixed case does not.
#[test]
#[ignore]
fn instance_corpus() {
    cell_corpus::write_pin();
    cell_corpus::run();
}

/// In the normal suite: every planned error form (tests/README.md, "Run-time
/// error tests") and the next 64 seeds print a model that parses and checks.
#[test]
fn error_forms_compile() {
    for seed in 0..error_forms::planned_seeds() + 64 {
        let form = error_forms::form(seed);
        let text = error_forms::render(&form);
        assert_eq!(
            text,
            error_forms::render(&error_forms::form(seed)),
            "seed {seed}"
        );
        let declarations = talia::parser::parse("main.tal", &text)
            .unwrap_or_else(|error| panic!("seed {seed}: {error}\n{text}"));
        if let Err(error) = crate::support::compile(declarations) {
            panic!("seed {seed}: {error}\n{text}");
        }
    }
}

/// Error forms (tests/README.md, "Run-time error tests"): the failing value of
/// each run-time error reached, unreached and legal, constant or read from a
/// state, in each host and place. The oracle of a job is native with the job
/// alone; TLC, Z3 and Apalache give its answer. With no TALIA_GEN_SEEDS the
/// planned seeds run (each row in each planned mode).
#[test]
#[ignore]
fn error_forms_agree() {
    let mut cfg = Config::from_env("error_forms_agree", 6);
    if std::env::var("TALIA_GEN_SEEDS").is_err() {
        cfg.seeds = 0..error_forms::planned_seeds();
    }
    let stats = Stats::default();
    let findings = Findings::default();
    let started = Instant::now();
    eprintln!(
        "error_forms_agree: engines {:?}, length {}, Apalache every {} seeds; {}",
        cfg.engines,
        cfg.length,
        cfg.apalache_every,
        cfg.describe()
    );
    let seeds = for_each_seed(&cfg, |seed| {
        error_run::run_seed(&cfg, seed, &stats, &findings)
    });
    stats.add("seeds", seeds);
    finish(&cfg, &stats, &findings, started, &|_| None);
}

/// In the normal suite: every breach model of the product (row, path, reading, reached or legal) and its direct
/// form parse and compile, so that a change of the grammar breaks this test and not the long run.
#[test]
fn breach_models_compile() {
    for seed in 0..breach::total_seeds() {
        let b = breach::breach(seed);
        for path in [breach::Path::Direct, b.path] {
            let text = breach::render(&b, path);
            let declarations = talia::parser::parse("main.tal", &text)
                .unwrap_or_else(|error| panic!("seed {seed} {path:?}: {error}\n{text}"));
            if let Err(error) = crate::support::compile(declarations) {
                panic!("seed {seed} {path:?}: {error}\n{text}");
            }
        }
    }
}

/// Breach paths (fuzz-tool): one breach of the error table in every place where a construct can stand; the answer
/// of the direct form (an invariant) is the oracle. With no TALIA_GEN_SEEDS the whole product runs.
#[test]
#[ignore]
fn breach_paths_agree() {
    let mut cfg = Config::from_env("breach_paths_agree", 6);
    if std::env::var("TALIA_GEN_SEEDS").is_err() {
        cfg.seeds = 0..breach::total_seeds();
    }
    let stats = Stats::default();
    let findings = Findings::default();
    let started = Instant::now();
    eprintln!("breach_paths_agree: {}", cfg.describe());
    let seeds = for_each_seed(&cfg, |seed| breach::run_seed(&cfg, seed, &stats, &findings));
    stats.add("seeds", seeds);
    finish(&cfg, &stats, &findings, started, &|_| None);
}
