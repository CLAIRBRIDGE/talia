use std::{
    collections::BTreeSet,
    path::{Path, PathBuf},
    sync::{
        Mutex,
        atomic::{AtomicBool, AtomicU64, Ordering},
    },
    time::{Duration, Instant},
};

use crate::{
    cover::{Coverage, Features},
    generated::harness::Outcome,
    inductive,
    oracle::{self, Class, Finding},
    probe,
    run::{self, Binary, EngineRun, Limits},
    spec::{ModelSpec, seeded_family_bytes},
};

#[derive(Clone, Debug)]
pub struct Options {
    pub new: Binary,
    pub old: Option<Binary>,
    pub engines: Vec<String>,
    pub apalache_every: u64,
    pub limits: Limits,
    pub jobs: usize,
    pub first_seed: u64,
    pub models: u64,
    pub out: PathBuf,
    pub deadline: Instant,
    pub batch_share: Duration,
    pub shrink: Duration,
    pub confirm: bool,
    pub z3: Option<PathBuf>,
    pub seeds_every: u64,
    pub inductive_every: u64,
    pub family: Option<u8>,
    pub rewrites: bool,
    pub forms: bool,
    pub min_available_gib: f64,
}

pub struct ModelResult {
    pub seed: u64,
    pub accepted: bool,
    pub features: Features,
    pub shape: String,
    pub findings: Vec<Finding>,
    pub runs: Vec<String>,
    pub commands: Vec<String>,
    pub cut: bool,
    pub tallies: Vec<String>,
}

#[derive(Clone, Debug)]
pub enum Scope {
    All {
        apalache: bool,
        seeds: bool,
        inductive: bool,
    },
    Only(String),
}

impl Scope {
    fn seeds(&self) -> bool {
        match self {
            Scope::All { seeds, .. } => *seeds,
            Scope::Only(run) => run.ends_with("seeds"),
        }
    }

    fn inductive(&self, engine: &str) -> bool {
        match self {
            Scope::All {
                inductive,
                apalache,
                ..
            } => *inductive && (engine != "apalache" || *apalache),
            Scope::Only(run) => run.ends_with("inductive"),
        }
    }

    fn wants(&self, binary: &str, engine: &str) -> bool {
        match self {
            Scope::All { apalache, .. } => engine != "apalache" || *apalache,
            Scope::Only(run) => run.contains(&format!("{binary} {engine}")),
        }
    }
}

fn native_without_answer(jobs: &[oracle::Job], names: &[String]) -> Vec<Finding> {
    jobs.iter()
        .filter(|j| {
            !matches!(
                j.actual.as_str(),
                "Holds" | "Counterexample" | "Witness" | "Unreachable"
            ) && !j.error.contains(oracle::RANGE_ERROR)
        })
        .map(|job| {
            let text = if job.error.is_empty() {
                &job.reason
            } else {
                &job.error
            };
            let line = text.lines().next().unwrap_or("");
            Finding {
                class: if job.actual == "ToolError" {
                    Class::ToolError
                } else {
                    Class::NoAnswer
                },
                cause: format!("native {}: {}", job.actual, crate::mask::mask(line, names)),
                run: "new native".into(),
                detail: format!("{job:?}"),
            }
        })
        .collect()
}

pub fn evaluate(
    options: &Options,
    spec: &ModelSpec,
    seed: u64,
    dir: &Path,
    scope: &Scope,
) -> ModelResult {
    if options.forms {
        return crate::spec_forms::evaluate(options, spec, seed, dir, scope);
    }
    let mut result = evaluate_files(
        options,
        &spec.files(),
        spec.length(),
        dir,
        scope,
        spec.expected_range_error(),
    );
    result.seed = seed;
    let answers = std::mem::replace(&mut result.features, spec.features());
    result.features.extend(answers);
    result.shape = spec.shape();
    result
}

pub fn evaluate_files(
    options: &Options,
    files: &[(String, String)],
    length: usize,
    dir: &Path,
    scope: &Scope,
    expected_range_error: Option<bool>,
) -> ModelResult {
    let names = crate::mask::names_of(files);
    let _ = std::fs::remove_dir_all(dir);
    run::write_model(dir, files);
    let mut result = ModelResult {
        seed: 0,
        accepted: false,
        features: Features::default(),
        shape: String::new(),
        findings: Vec::new(),
        runs: Vec::new(),
        commands: Vec::new(),
        cut: false,
        tallies: Vec::new(),
    };
    let go = |binary: &Binary, engine: &str, result: &mut ModelResult| -> EngineRun {
        let run = run::run_engine(binary, dir, engine, length, &options.limits);
        result.runs.push(format!("{} {}", run.binary, run.engine));
        result.commands.push(run.command.clone());
        run
    };
    let reference = go(&options.new, "native", &mut result);
    if reference.cut {
        result.cut = true;
        return result;
    }
    if let Some(old) = &options.old
        && scope.wants("old", "native")
    {
        let old_run = go(old, "native", &mut result);
        if old_run.cut {
            result.cut = true;
            return result;
        }
        result
            .findings
            .extend(oracle::old_against_new(&old_run, &reference, &names));
    }
    if let Some(expected) = expected_range_error {
        result
            .findings
            .extend(oracle::against_expected(&reference, expected));
    }
    if let Some(finding) = probe::over_time(&reference, &options.limits) {
        result.findings.push(finding);
    }
    if let Some(finding) = oracle::front_end(&reference, &names, files) {
        result.findings.push(finding);
        if let Outcome::Rejected(message) = &reference.outcome {
            result
                .findings
                .extend(crate::range_name::instance_path_in_refusal(
                    message,
                    files,
                    "new native",
                ));
        }
        return result;
    }
    result.accepted = true;
    let Outcome::Report(_, report) = &reference.outcome else {
        return result;
    };
    let native = oracle::jobs_of(report);
    result
        .findings
        .extend(native_without_answer(&native, &names));
    result.findings.extend(crate::range_name::unwritten_names(
        &native,
        &names,
        "new native",
    ));
    for engine in &options.engines {
        if !scope.wants("new", engine) {
            continue;
        }
        let run = go(&options.new, engine, &mut result);
        if run.cut {
            result.cut = true;
            return result;
        }
        if let Some(expected) = expected_range_error {
            result
                .findings
                .extend(oracle::against_expected(&run, expected));
        }
        if engine == "symbolic"
            && let Some(finding) = probe::over_time(&run, &options.limits)
        {
            result.findings.push(finding);
        }
        result
            .findings
            .extend(oracle::against_native(&native, &run, length, &names));
        if let Some(z3) = options
            .z3
            .as_deref()
            .filter(|_| engine == "symbolic" && scope.seeds())
        {
            result.runs.push("new symbolic seeds".into());
            result.findings.extend(probe::z3_seeds(
                &options.new,
                dir,
                length,
                &options.limits,
                z3,
            ));
        }
    }
    for job in inductive::picks(&native) {
        let mut runs = Vec::new();
        let name = inductive::name_of(job);
        for engine in ["symbolic", "apalache"] {
            if !options.engines.iter().any(|e| e == engine) || !scope.inductive(engine) {
                continue;
            }
            let run = run::run_inductive(&options.new, dir, engine, &name, &options.limits);
            result.runs.push(format!("{} {}", run.binary, run.engine));
            result.commands.push(run.command.clone());
            if run.cut {
                result.cut = true;
                return result;
            }
            let answer = inductive::answer(&run, &name);
            runs.push((run, answer));
        }
        let judged: Vec<_> = runs.iter().map(|(run, a)| (run, a.clone())).collect();
        result
            .findings
            .extend(inductive::judge(job, &judged, &names, &mut result.features));
    }
    result
}

pub struct Batch {
    pub results: Vec<ModelResult>,
    pub coverage: Coverage,
    pub stopped: Option<String>,
    pub seconds: f64,
}

pub fn run_batch(whole: &Options) -> Batch {
    let started = Instant::now();
    let mut batch_options = whole.clone();
    batch_options.limits.deadline = Some((started + whole.batch_share).min(whole.deadline));
    let options = &batch_options;
    let next = AtomicU64::new(0);
    let stop = AtomicBool::new(false);
    let stopped: Mutex<Option<String>> = Mutex::new(None);
    let results: Mutex<Vec<ModelResult>> = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for worker in 0..options.jobs {
            let (next, stop, stopped, results) = (&next, &stop, &stopped, &results);
            scope.spawn(move || {
                let dir = options.out.join(format!("work/w{worker}"));
                loop {
                    let n = next.fetch_add(1, Ordering::SeqCst);
                    if n >= options.models || stop.load(Ordering::SeqCst) {
                        break;
                    }
                    let reason = if run::mem_available_gib() < options.min_available_gib {
                        Some(format!(
                            "MemAvailable under {} GiB",
                            options.min_available_gib
                        ))
                    } else if started.elapsed() > options.batch_share {
                        Some(format!(
                            "the batch share of the deadline, {} s",
                            options.batch_share.as_secs()
                        ))
                    } else {
                        None
                    };
                    if let Some(reason) = reason {
                        stop.store(true, Ordering::SeqCst);
                        stopped
                            .lock()
                            .unwrap()
                            .get_or_insert(format!("{reason} at model {n}"));
                        break;
                    }
                    let seed = options.first_seed + n;
                    if options.rewrites {
                        let all = Scope::All {
                            apalache: false,
                            seeds: false,
                            inductive: false,
                        };
                        let result = crate::rewrites::evaluate(options, seed, &dir, &all);
                        if !result.cut {
                            results.lock().unwrap().push(result);
                        }
                        continue;
                    }
                    let spec = ModelSpec::from_bytes(&seeded_family_bytes(seed, options.family));
                    let apalache = n % options.apalache_every == 0;
                    let seeds = options.seeds_every > 0 && n % options.seeds_every == 0;
                    let inductive = options.inductive_every > 0 && n % options.inductive_every == 0;
                    let scope = Scope::All {
                        apalache,
                        seeds,
                        inductive,
                    };
                    let result = evaluate(options, &spec, seed, &dir, &scope);
                    if !result.cut {
                        results.lock().unwrap().push(result);
                    }
                }
                let _ = std::fs::remove_dir_all(&dir);
            });
        }
    });
    let mut results = results.into_inner().unwrap();
    results.sort_by_key(|r| r.seed);
    let mut coverage = Coverage::default();
    for result in &results {
        coverage.add_model(&result.features, result.accepted);
        for run in &result.runs {
            coverage.add_run(run);
        }
        for tally in &result.tallies {
            coverage.add_tally(tally);
        }
    }
    Batch {
        results,
        coverage,
        stopped: stopped.into_inner().unwrap(),
        seconds: started.elapsed().as_secs_f64(),
    }
}

pub fn keys(result: &ModelResult) -> BTreeSet<(Class, String)> {
    result
        .findings
        .iter()
        .map(|f| (f.class, f.cause.clone()))
        .collect()
}
