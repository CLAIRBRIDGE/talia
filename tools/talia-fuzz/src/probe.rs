use std::{
    collections::BTreeSet,
    fs,
    path::{Path, PathBuf},
    time::Duration,
};

use crate::{
    oracle::{Class, Finding},
    run::{Binary, EngineRun, Limits, command_line, run_words},
};

pub const GRACE_S: u64 = 30;
const SEEDS: u64 = 5;
const QUESTION_FILES: usize = 6;
const Z3_SECONDS: u64 = 20;

pub fn over_time(run: &EngineRun, limits: &Limits) -> Option<Finding> {
    let allowed = (limits.timeout_s + GRACE_S) as f64;
    (run.seconds > allowed).then(|| Finding {
        class: Class::TimeLimit,
        cause: format!(
            "{}: the run is not over {GRACE_S} s after --timeout {}",
            run.engine, limits.timeout_s
        ),
        run: format!("{} {}", run.binary, run.engine),
        detail: format!("{:.1} s; {}", run.seconds, run.command),
    })
}

fn smt_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).into_iter().flatten().flatten() {
        let path = entry.path();
        if path.is_dir() {
            smt_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "smt2") {
            out.push(path);
        }
    }
}

fn answers(z3: &Path, file: &Path, seed: u64, limits: &Limits) -> Option<Vec<String>> {
    let mut words: Vec<String> = [
        "systemd-run",
        "--user",
        "--scope",
        "-q",
        "-p",
        "MemoryMax=3G",
        "-p",
        "MemorySwapMax=0",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect();
    if let Some(cpus) = &limits.cpus {
        words.extend(["taskset".to_string(), "-c".to_string(), cpus.clone()]);
    }
    words.extend([
        z3.display().to_string(),
        format!("-T:{Z3_SECONDS}"),
        format!("smt.random_seed={seed}"),
        format!("sat.random_seed={seed}"),
        file.display().to_string(),
    ]);
    let dir = file.parent().unwrap_or(Path::new("."));
    let outer = Duration::from_secs(2 * Z3_SECONDS);
    let done = run_words(&words, dir, None, outer, limits.deadline);
    if done.cut {
        return None;
    }
    let found: Vec<String> = done
        .stdout
        .lines()
        .map(str::trim)
        .filter(|l| matches!(*l, "sat" | "unsat" | "unknown" | "timeout"))
        .map(str::to_string)
        .collect();
    if found.is_empty() && done.seconds > Z3_SECONDS as f64 {
        return Some(vec!["timeout".into()]);
    }
    Some(found)
}

pub fn z3_seeds(
    binary: &Binary,
    dir: &Path,
    length: usize,
    limits: &Limits,
    z3: &Path,
) -> Vec<Finding> {
    let smt = dir.join("smt");
    let _ = fs::remove_dir_all(&smt);
    let mut words = command_line(binary, "symbolic", length, limits);
    words.extend(["--save-smt".to_string(), "smt".to_string()]);
    let outer = Duration::from_secs(limits.timeout_s * 2 + 30);
    if run_words(&words, dir, Some("TALIA_Z3"), outer, limits.deadline).cut {
        return Vec::new();
    }
    let mut files = Vec::new();
    smt_files(&smt, &mut files);
    files.sort();
    if files.len() > QUESTION_FILES {
        let step = files.len() as f64 / QUESTION_FILES as f64;
        let mut picked: Vec<PathBuf> = (0..QUESTION_FILES - 1)
            .map(|i| files[(i as f64 * step) as usize].clone())
            .collect();
        picked.push(files[files.len() - 1].clone());
        files = picked;
    }
    let mut kinds: BTreeSet<(Class, String)> = BTreeSet::new();
    let mut detail = String::new();
    for file in &files {
        let by_seed: Option<Vec<Vec<String>>> = (0..SEEDS)
            .map(|seed| answers(z3, file, seed, limits))
            .collect();
        let Some(by_seed) = by_seed else {
            break;
        };
        let questions = by_seed.iter().map(Vec::len).max().unwrap_or(0);
        for q in 0..questions {
            let values: BTreeSet<&str> = by_seed
                .iter()
                .map(|a| a.get(q).map_or("missing", String::as_str))
                .collect();
            if values.len() < 2 {
                continue;
            }
            let all: Vec<&str> = values.iter().copied().collect();
            let class = if values.contains("sat") && values.contains("unsat") {
                Class::WrongAnswer
            } else {
                Class::BySeed
            };
            kinds.insert((
                class,
                format!(
                    "Z3 answer changes with the random seed ({})",
                    all.join(", ")
                ),
            ));
            detail.push_str(&format!("{} question {q}: {by_seed:?}\n", file.display()));
        }
    }
    let _ = fs::remove_dir_all(&smt);
    kinds
        .into_iter()
        .map(|(class, cause)| Finding {
            class,
            cause,
            run: format!("{} symbolic seeds", binary.label),
            detail: detail.clone(),
        })
        .collect()
}
