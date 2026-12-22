//! The run of one error form (error_forms.rs): each job alone on native (the
//! oracle), the same job alone on TLC and on Apalache, the model on Z3 (each
//! job alone by design); Z3 and Apalache at a length of
//! at least the native depth plus 1. A reached form must fail with the text of
//! its row on native; an unreached form and a legal form must hold. Each other
//! engine must give the native answer of the job: the same text and place, or a
//! hold.

use crate::generated::{
    error_forms::{Form, Guard, Mode, Value, form, render},
    error_table::{Answer, answer, run_engine},
    harness::*,
};

const JOBS: [&str; 2] = ["<structural>", "p"];
/// The deepest native state of a form: `x` takes 0 and 1, `y` one value of a
/// `choose` (error_forms.rs). Z3 and Apalache run at least one step more.
const DEPTH: usize = 2;

/// An open fault of an engine that a form shows today. An entry is removed
/// when the fault is repaired; the test then fails if the fault is back.
/// The names are those of the Z3 census (2026-11-13) and
/// of the report of the job that wrote this test.
fn known(form: &Form, engine: &str, native: &Answer, got: &Answer) -> Option<&'static str> {
    let holds = matches!(native, Answer::Verdict(v) if v == "Holds");
    let error = |needle: &str| matches!(got, Answer::Error(_, t) if t.contains(needle));
    let constant = form.value != Value::State;
    match engine {
        "symbolic" if !holds && form.row.id == "overflow" && constant => {
            // The text form of fault F6 (kept by the Z3 sites change): a reached
            // constant overflow on Z3 is at the operator, as on native, with
            // another text.
            error("constant integer arithmetic overflow").then_some("F6-TEXT")
        }
        "tlc" | "apalache" if form.row.id == "recursive_requires_outer" => {
            error("recursive call to 'down' violates requires").then_some("TLA-OUTER-REQUIRES")
        }
        _ => None,
    }
}

/// The answer that `engine` must give for a job whose native answer is `native`.
fn expected(form: &Form, engine: &str, native: &Answer) -> Option<Answer> {
    let bounded = matches!(engine, "symbolic" | "apalache");
    match native {
        Answer::Verdict(v) if v == "Holds" && bounded => {
            Some(Answer::Verdict("BoundedHolds".into()))
        }
        Answer::Verdict(_) => Some(native.clone()),
        // Decided: mathematical integers on Z3 and Apalache.
        Answer::Error(..) if bounded && form.row.id == "overflow" => {
            Some(Answer::Verdict("BoundedHolds".into()))
        }
        Answer::Error(..) => Some(native.clone()),
        _ => None,
    }
}

/// The problems of one form against the construction and the other engines.
fn compare(
    cfg: &Config,
    form: &Form,
    dir: &std::path::Path,
    stats: &Stats,
) -> Vec<(String, String, Vec<String>)> {
    let mut found = Vec::new();
    let mut native = Vec::new();
    for job in JOBS {
        let (outcome, command) = run_engine(dir, "main.tal", "native", 1, Some(job));
        native.push((answer(&outcome, job), command));
    }
    stats.add("engine runs native", 2);
    let tag = format!("[{} {:?}]", form.row.id, form.mode);
    // The construction: a reached form fails with the text of its row, the
    // others hold.
    let fails = native
        .iter()
        .any(|(a, _)| matches!(a, Answer::Error(_, t) if t == form.row.text));
    let holds = native
        .iter()
        .all(|(a, _)| matches!(a, Answer::Verdict(v) if v == "Holds"));
    let built = if form.mode == Mode::Reached {
        fails
    } else {
        holds
    };
    if !built {
        let answers: Vec<String> = native.iter().map(|(a, _)| a.to_string()).collect();
        found.push((
            format!("native: {tag} not the answer of the construction"),
            format!("native: {answers:?}\ncommand: {}", native[1].1),
            vec![],
        ));
        return found;
    }
    let length = cfg.length.max(DEPTH + 1);
    for engine in &cfg.engines {
        let engine = engine.as_str();
        if engine == "apalache" && !form.seed.is_multiple_of(cfg.apalache_every) {
            continue;
        }
        // TLC has 32-bit integers: the overflow forms are not for TLC.
        if engine == "tlc" && form.row.id == "overflow" {
            continue;
        }
        // Z3 checks each job alone: one run. TLC and Apalache share a run between
        // the jobs, as native does: each job runs alone, as the oracle.
        let whole =
            (engine == "symbolic").then(|| run_engine(dir, "main.tal", engine, length, None));
        stats.add(
            &format!("engine runs {engine}"),
            if whole.is_some() { 1 } else { 2 },
        );
        for (index, job) in JOBS.iter().enumerate() {
            let single;
            let (outcome, command) = match &whole {
                Some((outcome, command)) => (outcome, command.clone()),
                None => {
                    single = run_engine(dir, "main.tal", engine, length, Some(job));
                    (&single.0, single.1.clone())
                }
            };
            let got = answer(outcome, job);
            let native_answer = &native[index].0;
            let Some(want) = expected(form, engine, native_answer) else {
                continue;
            };
            match &got {
                Answer::Refused(text) => {
                    stats.add(&format!("{engine} refused: {}", normalize(text)), 1);
                    continue;
                }
                Answer::Failed(text) if text.contains("Timeout") || text.contains("limit") => {
                    stats.add(&format!("{engine} timeouts and limits (not compared)"), 1);
                    continue;
                }
                _ => {}
            }
            stats.add(&format!("{engine} jobs compared"), 1);
            if got == want {
                continue;
            }
            if let Some(fault) = known(form, engine, native_answer, &got) {
                stats.add(&format!("known open fault {fault}"), 1);
                continue;
            }
            let problem = match (&want, &got) {
                (Answer::Error(p, t), Answer::Error(q, u)) if t == u && p != q => "place differs",
                (Answer::Error(..), Answer::Error(..)) => "text differs",
                (Answer::Error(..), Answer::Verdict(_)) => "missed error",
                (Answer::Verdict(_), Answer::Error(..)) => "false error",
                _ => "other answer",
            };
            found.push((
                format!("{engine}: {problem} {tag}"),
                format!(
                    "job {job}\nnative: {native_answer}\n{engine}: {got}\nexpected: {want}\ncommand: {command}"
                ),
                vec![engine.to_string(), job.to_string()],
            ));
        }
    }
    found
}

pub fn run_seed(cfg: &Config, seed: u64, stats: &Stats, findings: &Findings) {
    let form = form(seed);
    let text = render(&form);
    let files = vec![("main.tal".to_string(), text)];
    let dir = cfg.work.join(format!("seed{seed}"));
    write_files(&dir, &files);
    stats.add("forms", 1);
    stats.add(&format!("forms {:?}", form.mode), 1);
    if form.guard != Guard::None {
        stats.add(&format!("guard {:?}", form.guard), 1);
    }
    stats.add(&format!("host {:?}", form.host), 1);
    let found = compare(cfg, &form, &dir, stats);
    let none = found.is_empty();
    for (signature, detail, extra) in found {
        findings.add(
            cfg,
            Finding {
                seed,
                form: form.row.id.into(),
                signature,
                detail: format!("{}\n{detail}", form.label()),
                files: files.clone(),
                base: vec![],
                command: format!("TALIA_GEN_SEEDS={seed}"),
                extra,
            },
        );
    }
    if none {
        let _ = std::fs::remove_dir_all(&dir);
    }
}
