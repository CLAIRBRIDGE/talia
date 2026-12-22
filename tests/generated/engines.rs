//! Engine agreement on generated models: native and TLC
//! report the same outcomes, state counts for complete explorations and trace
//! lengths; Apalache and Z3 report the bounded outcome the native result
//! implies for bounded safety (invariants, reach, the structural job).

use std::{path::Path, time::Duration};

use crate::generated::{
    forms::Form,
    generator,
    harness::*,
    minimize,
    model::Model,
    rewrite::{prop_kind, render_form},
};

fn args(engine: &str, cfg: &Config, filter: Option<(&str, &str)>) -> Vec<String> {
    let mut args: Vec<String> = ["check", "main.tal", "--json", "--engine", engine]
        .iter()
        .map(|s| s.to_string())
        .collect();
    match engine {
        "parity" | "native" => args.extend([
            "--workers".into(),
            "1".into(),
            "--memory-limit".into(),
            crate::generated::rewrite::memory_limit_mb().to_string(),
        ]),
        _ => args.extend(["--length".into(), cfg.length.to_string()]),
    }
    args.extend(["--timeout".into(), cfg.timeout.to_string()]);
    if let Some((property, scenario)) = filter {
        args.extend([
            "--property".into(),
            property.to_string(),
            "--scenario".into(),
            scenario.to_string(),
        ]);
    }
    args
}

fn run(cfg: &Config, dir: &Path, engine: &str, filter: Option<(&str, &str)>) -> (Outcome, String) {
    let args = args(engine, cfg, filter);
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    // TLC and Apalache run one process per job, each under `--timeout`; the
    // whole run is cut at TALIA_GEN_RUN_LIMIT and counted, not reported.
    let limit = Duration::from_secs(
        std::env::var("TALIA_GEN_RUN_LIMIT")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(300),
    );
    let outcome = classify(&talia(dir, &refs, limit));
    (outcome, format!("{} {}", talia_bin(), args.join(" ")))
}

/// What a bounded engine must report for a job, given the native result.
fn bounded_expectation(
    native: &Job,
    kind: &str,
    length: usize,
) -> Option<(&'static str, Option<usize>)> {
    let transitions = native.steps.map(|s| s.saturating_sub(1));
    match (kind, native.actual.as_str()) {
        ("invariant", "Holds") => Some(("BoundedHolds", None)),
        ("invariant", "Counterexample") => match transitions {
            Some(t) if t <= length => Some(("Counterexample", native.steps)),
            Some(_) => Some(("BoundedHolds", None)),
            None => None,
        },
        ("reach", "Witness") => match transitions {
            Some(t) if t <= length => Some(("Witness", native.steps)),
            Some(_) => Some(("BoundedUnreachable", None)),
            None => None,
        },
        ("reach", "Unreachable") => Some(("BoundedUnreachable", None)),
        _ => None,
    }
}

/// The start of an engine error, normalized: long errors quote the whole
/// generated formula, which differs between seeds.
fn short(message: &str) -> String {
    normalize(message).chars().take(70).collect()
}

fn unsupported(message: &str) -> bool {
    message.contains("not supported")
}

/// A property's kind (`invariant`, `reach`, `temporal`) by name.
pub type Kinds<'a> = &'a dyn Fn(&str) -> &'static str;

/// Disagreements of one engine run with the native jobs.
pub fn compare_engine(
    kinds: Kinds,
    cfg: &Config,
    engine: &str,
    native: &[Job],
    outcome: &Outcome,
    stats: Option<&Stats>,
) -> Vec<(String, String, Vec<String>)> {
    let note = |name: &str| {
        if let Some(stats) = stats {
            stats.add(name, 1);
        }
    };
    let jobs = match outcome {
        Outcome::Crash(sig) => {
            return vec![(format!("{engine}: crash: {sig}"), String::new(), vec![])];
        }
        Outcome::Hang => {
            note(&format!("{engine} runs over the run limit (not compared)"));
            return vec![];
        }
        Outcome::Rejected(message) if unsupported(message) => {
            note(&format!("{engine} unsupported: {}", normalize(message)));
            return vec![];
        }
        Outcome::Rejected(message) => {
            return vec![(
                format!(
                    "{engine}: rejected a model native accepts: {}",
                    normalize(message)
                ),
                message.clone(),
                vec![],
            )];
        }
        Outcome::Report(jobs, _) => jobs,
    };
    let mut out = Vec::new();
    for nj in native {
        let kind = kinds(&nj.property);
        let Some((expected, steps)) = bounded_expectation(nj, kind, cfg.length) else {
            note(&format!("{engine} jobs not comparable"));
            continue;
        };
        let Some(ej) = jobs
            .iter()
            .find(|j| j.property == nj.property && j.scenario == nj.scenario && j.spec == nj.spec)
        else {
            out.push((
                format!("{engine}: job {} missing", normalize(&nj.property)),
                String::new(),
                vec![],
            ));
            continue;
        };
        let error = ej.error.clone().unwrap_or_default();
        if ej.actual == "ToolError" && unsupported(&error) {
            note(&format!("{engine} unsupported: {}", normalize(&error)));
            continue;
        }
        if ej.actual == "Timeout" {
            note(&format!("{engine} timeouts"));
            continue;
        }
        note(&format!("{engine} jobs compared"));
        let extra = vec![engine.to_string(), nj.property.clone(), nj.scenario.clone()];
        if ej.actual != expected {
            out.push((
                format!(
                    "{engine} vs native: {kind} {} expects {expected}, got {}{}",
                    normalize(&nj.property),
                    ej.actual,
                    if error.is_empty() {
                        String::new()
                    } else {
                        format!(": {}", short(&error))
                    }
                ),
                format!("native: {nj:?}\n{engine}: {ej:?}"),
                extra,
            ));
        } else if steps.is_some() && ej.steps != steps {
            out.push((
                format!("{engine} vs native: {kind} trace length differs"),
                format!("native: {nj:?}\n{engine}: {ej:?}"),
                extra,
            ));
        }
    }
    out
}

/// TLC against native, from one `--engine parity` report.
pub fn compare_tlc(
    kinds: Kinds,
    outcome: &Outcome,
    stats: Option<&Stats>,
) -> (Vec<Job>, Vec<(String, String, Vec<String>)>) {
    let note = |name: &str| {
        if let Some(stats) = stats {
            stats.add(name, 1);
        }
    };
    let (jobs, report) = match outcome {
        Outcome::Report(jobs, report) => (jobs, report),
        Outcome::Crash(sig) => {
            return (
                vec![],
                vec![(format!("tlc/native: crash: {sig}"), String::new(), vec![])],
            );
        }
        Outcome::Hang => {
            note("tlc/native runs over the run limit (not compared)");
            return (vec![], vec![]);
        }
        Outcome::Rejected(_) => return (vec![], vec![]),
    };
    let native: Vec<Job> = jobs
        .iter()
        .filter(|j| j.engine == "native")
        .cloned()
        .collect();
    let tlc: Vec<&Job> = jobs.iter().filter(|j| j.engine == "tlc").collect();
    let cannot_check = |j: &Job| {
        report["comparison"]["tlc_cannot_check"]
            .as_array()
            .is_some_and(|list| {
                list.iter().any(|c| {
                    c["property"] == j.property.as_str()
                        && c["scenario"] == j.scenario.as_str()
                        && c["spec"] == j.spec.as_str()
                })
            })
    };
    let mut out = Vec::new();
    for nj in &native {
        let extra = vec!["tlc".to_string(), nj.property.clone(), nj.scenario.clone()];
        let Some(tj) = tlc
            .iter()
            .find(|j| j.property == nj.property && j.scenario == nj.scenario && j.spec == nj.spec)
        else {
            out.push((
                format!("tlc: job {} missing", normalize(&nj.property)),
                String::new(),
                extra,
            ));
            continue;
        };
        if cannot_check(nj) {
            note("tlc cannot check (integer range)");
            continue;
        }
        if tj.actual == "Timeout" || nj.actual == "Timeout" {
            note("tlc/native timeouts");
            continue;
        }
        note("tlc jobs compared");
        let detail = format!("native: {nj:?}\ntlc: {tj:?}");
        if tj.actual != nj.actual {
            let error = tj.error.clone().unwrap_or_default();
            out.push((
                format!(
                    "tlc vs native: {} tlc {} native {}{}",
                    normalize(&nj.property),
                    tj.actual,
                    nj.actual,
                    if error.is_empty() {
                        String::new()
                    } else {
                        format!(": {}", short(&error))
                    }
                ),
                detail,
                extra,
            ));
        } else if nj.actual == "Holds" && tj.states != nj.states {
            out.push((
                format!(
                    "tlc vs native: {} state count differs",
                    normalize(&nj.property)
                ),
                detail,
                extra,
            ));
        } else if matches!(
            nj.actual.as_str(),
            "Counterexample" | "Witness" | "Deadlock"
        ) && kinds(&nj.property) != "temporal"
            && tj.steps != nj.steps
        {
            // Only safety traces are shortest on both engines; liveness
            // lassos may differ (the CLI's own comparison does the same).
            out.push((
                format!(
                    "tlc vs native: {} trace length differs",
                    normalize(&nj.property)
                ),
                detail,
                extra,
            ));
        }
    }
    let disagree = report["comparison"]["engines_disagree_count"]
        .as_u64()
        .unwrap_or(0);
    if disagree > 0 && out.is_empty() {
        out.push((
            "tlc vs native: the CLI comparison reports a disagreement the jobs do not show".into(),
            report["comparison"].to_string(),
            vec![],
        ));
    }
    (native, out)
}

pub fn run_seed(cfg: &Config, seed: u64, stats: &Stats, findings: &Findings) {
    let model = generator::generate(seed);
    let (files, _) = render_form(&model, &Form::base());
    let dir = cfg.work.join(format!("seed{seed}"));
    write_files(&dir, &files);
    stats.add("models", 1);
    let tlc = cfg.engines.iter().any(|e| e == "tlc");
    let (outcome, command) = run(cfg, &dir, if tlc { "parity" } else { "native" }, None);
    stats.add("engine runs native", 1);
    if tlc {
        stats.add("engine runs tlc", 1);
    }
    let kinds = |name: &str| prop_kind(&model, name);
    let mut found = Vec::new();
    let native = if tlc {
        let (native, problems) = compare_tlc(&kinds, &outcome, Some(stats));
        found.extend(problems.into_iter().map(|p| (p, command.clone())));
        native
    } else {
        match &outcome {
            Outcome::Report(jobs, _) => jobs.clone(),
            _ => vec![],
        }
    };
    if let Outcome::Rejected(_) = outcome {
        stats.add("models rejected (skipped)", 1);
    }
    if !native.is_empty() {
        stats.add("models checked", 1);
        stats.add("native jobs", native.len() as u64);
        for engine in ["symbolic", "apalache"] {
            if !cfg.engines.iter().any(|e| e == engine) {
                continue;
            }
            if engine == "apalache" && !seed.is_multiple_of(cfg.apalache_every) {
                continue;
            }
            let (outcome, command) = run(cfg, &dir, engine, None);
            stats.add(&format!("engine runs {engine}"), 1);
            for p in compare_engine(&kinds, cfg, engine, &native, &outcome, Some(stats)) {
                found.push((p, command.clone()));
            }
        }
    }
    let none = found.is_empty();
    for ((signature, detail, extra), command) in found {
        findings.add(
            cfg,
            Finding {
                seed,
                form: "base".into(),
                signature,
                detail,
                files: files.clone(),
                base: vec![],
                command,
                extra,
            },
        );
    }
    if none {
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// The signatures of `main.tal` in `dir` against one engine (`tlc` runs
/// `--engine parity`), optionally for one property and scenario: what the
/// minimizer keeps and the corpus replays. The flag is true when a run went
/// over the run limit or a job timed out, so a missing signature proves nothing.
pub fn signatures(
    cfg: &Config,
    dir: &Path,
    kinds: Kinds,
    engine: &str,
    filter: Option<(&str, &str)>,
) -> (Vec<String>, bool) {
    let inconclusive = |outcome: &Outcome| match outcome {
        Outcome::Hang => true,
        Outcome::Report(jobs, _) => jobs.iter().any(|j| j.actual == "Timeout"),
        _ => false,
    };
    if engine == "tlc" {
        let (outcome, _) = run(cfg, dir, "parity", filter);
        let found = compare_tlc(kinds, &outcome, None).1;
        return (
            found.into_iter().map(|p| p.0).collect(),
            inconclusive(&outcome),
        );
    }
    let (native, _) = run(cfg, dir, "native", filter);
    let Outcome::Report(jobs, _) = &native else {
        return (vec![], inconclusive(&native));
    };
    let (outcome, _) = run(cfg, dir, engine, filter);
    let found = compare_engine(kinds, cfg, engine, jobs, &outcome, None);
    (
        found.into_iter().map(|p| p.0).collect(),
        inconclusive(&native) || inconclusive(&outcome),
    )
}

pub fn minimize_finding(
    cfg: &Config,
    findings: &Findings,
    index: usize,
) -> Option<(Vec<(String, String)>, String)> {
    let (seed, signature, extra) =
        findings.with(index, |f| (f.seed, f.signature.clone(), f.extra.clone()));
    let [engine, property, scenario] = <[String; 3]>::try_from(extra).ok()?;
    let model = generator::generate(seed);
    let dir = cfg.work.join(format!("minimize-{index}"));
    let filter = Some((property.as_str(), scenario.as_str()));
    let fails = |m: &Model| {
        let (files, _) = render_form(m, &Form::base());
        write_files(&dir, &files);
        let kinds = |name: &str| prop_kind(m, name);
        signatures(cfg, &dir, &kinds, &engine, filter)
            .0
            .contains(&signature)
    };
    let result = minimize::minimize(&model, &fails, cfg.minimize_budget);
    let _ = std::fs::remove_dir_all(&dir);
    Some((
        render_form(&result.model, &Form::base()).0,
        format!(
            "{} edits kept of {} tried in {:.0}s; check with --engine {} --property {property} --scenario {scenario}",
            result.steps,
            result.tries,
            result.secs,
            if engine == "tlc" {
                "parity"
            } else {
                engine.as_str()
            }
        ),
    ))
}
