//! Crash fuzzing: parsing, checking, every engine's
//! lowering (TLC/native, Apalache, the native explorer's tables), the view and
//! `fmt` never panic, overflow the stack, hang or report an internal error.
//!
//! Inputs: generated models and repository `.tal` files, unmutated and with
//! token and line mutations, plus random token streams. Cases run in a worker
//! process (this test binary, `fuzz_worker`), so an abort is recorded against
//! the case that caused it and the run goes on.

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::{Duration, Instant},
};

use crate::generated::{
    forms::Form,
    generator,
    harness::*,
    printer::{self, TokenKind},
    rewrite::render_form,
    rng::Rng,
};

// ----- inputs -----

pub fn repository_sources() -> Vec<(String, String)> {
    fn collect(path: &Path, out: &mut Vec<PathBuf>) {
        let Ok(entries) = fs::read_dir(path) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                collect(&path, out);
            } else if path.extension().is_some_and(|e| e == "tal") {
                out.push(path);
            }
        }
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut paths = Vec::new();
    for dir in ["tests", "examples", "libraries"] {
        collect(&root.join(dir), &mut paths);
    }
    paths.sort();
    paths
        .into_iter()
        .filter_map(|p| {
            let text = fs::read_to_string(&p).ok()?;
            let name = p.strip_prefix(root).unwrap_or(&p).display().to_string();
            Some((name, text))
        })
        .collect()
}

pub fn mutate(text: &str, rng: &mut Rng) -> (String, Vec<String>) {
    let mut text = text.to_string();
    let mut log = Vec::new();
    for _ in 0..1 + rng.below(3) {
        let tokens = printer::lex(&text);
        let mut parts: Vec<String> = tokens.iter().map(|t| t.text.clone()).collect();
        let significant: Vec<usize> = tokens
            .iter()
            .enumerate()
            .filter(|(_, t)| !matches!(t.kind, TokenKind::Space | TokenKind::Comment))
            .map(|(i, _)| i)
            .collect();
        if significant.is_empty() {
            break;
        }
        let at = *rng.pick(&significant);
        match rng.below(9) {
            0 => {
                log.push(format!("delete {:?}", parts[at]));
                parts[at].clear();
            }
            1 => {
                log.push(format!("duplicate {:?}", parts[at]));
                let copy = format!("{} {}", parts[at], parts[at]);
                parts[at] = copy;
            }
            2 => {
                let pos = significant.iter().position(|i| *i == at).unwrap();
                if let Some(&next) = significant.get(pos + 1) {
                    log.push(format!("swap {:?} {:?}", parts[at], parts[next]));
                    parts.swap(at, next);
                }
            }
            3 => {
                let token = *rng.pick(printer::VOCABULARY);
                log.push(format!("replace {:?} with {token:?}", parts[at]));
                parts[at] = token.to_string();
            }
            4 => {
                let token = *rng.pick(printer::VOCABULARY);
                log.push(format!("insert {token:?} before {:?}", parts[at]));
                parts[at] = format!("{token} {}", parts[at]);
            }
            5..=7 => {
                let joined = parts.concat();
                let mut lines: Vec<&str> = joined.lines().collect();
                if lines.is_empty() {
                    continue;
                }
                let i = rng.below(lines.len());
                match rng.below(3) {
                    0 => {
                        log.push(format!("delete line {}", i + 1));
                        lines.remove(i);
                    }
                    1 => {
                        log.push(format!("duplicate line {}", i + 1));
                        lines.insert(i, lines[i]);
                    }
                    _ => {
                        let j = rng.below(lines.len());
                        log.push(format!("swap lines {} {}", i + 1, j + 1));
                        lines.swap(i, j);
                    }
                }
                text = lines.join("\n") + "\n";
                continue;
            }
            _ => {
                let joined = parts.concat();
                let chars: Vec<char> = joined.chars().collect();
                let cut = rng.below(chars.len().max(1));
                log.push(format!("truncate at {cut}"));
                text = chars[..cut].iter().collect();
                continue;
            }
        }
        text = parts.concat();
    }
    (text, log)
}

pub fn random_stream(rng: &mut Rng) -> String {
    let n = 1 + rng.below(120);
    let mut text = String::new();
    for _ in 0..n {
        text.push_str(rng.pick::<&str>(printer::VOCABULARY));
        text.push(if rng.chance(0.15) { '\n' } else { ' ' });
    }
    text
}

pub struct Case {
    pub origin: String,
    pub text: String,
}

pub fn cases_for(seed: u64, sources: &[(String, String)], mutants: usize) -> Vec<Case> {
    let mut rng = Rng::new(seed ^ 0xF022);
    let model = generator::generate(seed);
    let (files, _) = render_form(&model, &Form::base());
    let generated = files[0].1.clone();
    let mut cases = vec![Case {
        origin: format!("generated seed {seed}"),
        text: generated.clone(),
    }];
    for i in 0..mutants {
        let (text, log) = mutate(&generated, &mut rng);
        cases.push(Case {
            origin: format!("generated seed {seed}, mutant {i}: {}", log.join("; ")),
            text,
        });
    }
    if !sources.is_empty() {
        let (name, source) = &sources[(seed as usize) % sources.len()];
        cases.push(Case {
            origin: name.clone(),
            text: source.clone(),
        });
        for i in 0..mutants {
            let (text, log) = mutate(source, &mut rng);
            cases.push(Case {
                origin: format!("{name}, mutant {i}: {}", log.join("; ")),
                text,
            });
        }
    }
    for i in 0..5 {
        cases.push(Case {
            origin: format!("random tokens seed {seed} #{i}"),
            text: random_stream(&mut rng),
        });
    }
    cases
}

// ----- the pipeline, run inside the worker -----

const FILE: &str = "main.tal";

fn stage<T>(name: &str, f: impl FnOnce() -> T) -> Result<T, String> {
    catch(f).map_err(|panic| format!("panic in {name}: {}", panic_sig(&panic)))
}

fn panic_sig(panic: &str) -> String {
    // "panicked at src/x.rs:1:2: message" -> keep the location, normalize the message.
    match panic.split_once(": ") {
        Some((location, message)) => {
            let message = message.lines().next().unwrap_or("");
            format!("{location}: {}", normalize(message))
        }
        None => panic.to_string(),
    }
}

fn internal_error(stage: &str, message: &str) -> Result<(), String> {
    if internal(message) {
        Err(format!("internal error in {stage}: {}", normalize(message)))
    } else {
        Ok(())
    }
}

/// Runs one input through every front-end stage. `Err` is a finding.
pub fn pipeline(text: &str) -> Result<(), String> {
    pipeline_files(&[(FILE.to_string(), text.to_string())])
}

/// The same for a model of several files. The first file is the entry.
pub fn pipeline_files(files: &[(String, String)]) -> Result<(), String> {
    pipeline_files_with(files, true)
}

/// The same; `apalache: false` leaves out the Apalache lowering stage.
pub fn pipeline_files_with(files: &[(String, String)], apalache: bool) -> Result<(), String> {
    let mut all_parse = true;
    for (path, text) in files {
        all_parse &= parse_and_format(path, text)?;
    }
    if !all_parse {
        return Ok(());
    }
    let entry = files[0].0.as_str();
    let provider = talia::modules::FileMapProvider::new(files.iter().cloned().collect())
        .map_err(|e| format!("file map: {e}"))?;
    let project = match stage("load", || talia::modules::load(&provider, entry))? {
        Ok(project) => project,
        Err(error) => return internal_error("load", &error.to_string()),
    };
    check_and_lower(project, entry, apalache)
}

/// Parses and formats one file. `Ok(false)`: the parser refuses the file.
fn parse_and_format(file: &str, text: &str) -> Result<bool, String> {
    let parsed = stage("parse", || talia::parser::parse_module(file, text))?;
    if let Err(error) = &parsed {
        internal_error("parse", &error.to_string())?;
    }
    let formatted = stage("fmt", || talia::format::format_checked(file, text))?;
    match &formatted {
        Ok(output) => {
            let again = stage("fmt", || talia::format::format_checked(file, output))?;
            match again {
                Ok(second) if &second == output => {}
                Ok(_) => return Err("fmt is not idempotent".into()),
                Err(error) => {
                    return Err(format!(
                        "fmt refuses its own output: {}",
                        normalize(&error.to_string())
                    ));
                }
            }
            if parsed.is_err() {
                return Err("fmt formats a file the parser rejects".into());
            }
        }
        Err(error) => internal_error("fmt", &error.to_string())?,
    }
    let _ = stage("fmt tokens", || talia::format::format_source(text))?;
    Ok(parsed.is_ok())
}

/// Checks a loaded project and lowers it for every engine.
fn check_and_lower(
    project: talia::modules::Project,
    entry: &str,
    apalache: bool,
) -> Result<(), String> {
    let authored = project.declarations.clone();
    let checked = match stage("check", || {
        talia::check::check_with_names(project.declarations, project.names)
    })? {
        Ok(checked) => checked,
        Err(error) => return internal_error("check", &error.to_string()),
    };
    stage("warnings", || talia::check::warnings(&checked))?;
    let compiled = stage("lower (TLC/native)", || {
        talia::backend::compile(&checked, "Model")
    })?;
    let compiled = match compiled {
        Ok(c) => Some(c),
        Err(error) => {
            internal_error("lower (TLC/native)", &error.to_string())?;
            None
        }
    };
    if apalache
        && let Err(error) = stage("lower (Apalache)", || {
            talia::backend::compile_apalache(&checked, "Model", Some(1))
        })?
    {
        internal_error("lower (Apalache)", &error.to_string())?;
    }
    if let Some(compilation) = &compiled {
        stage("native explorer", || {
            let arena = talia::explore::ValueArena::default();
            let explorer = talia::explore::Explorer::new(&compilation.source, &checked, &arena);
            drop(explorer);
        })?;
    }
    stage("view", || {
        let view = talia::view::analyze(&checked, &authored);
        talia::view::text(&view, entry, false)
    })?;
    Ok(())
}

/// The worker: runs `case-N.tal` from `start` on, one at a time.
pub fn worker(dir: &Path) {
    install_panic_hook();
    single_case_mode();
    let count: usize = fs::read_to_string(dir.join("count"))
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    let start: usize = fs::read_to_string(dir.join("start"))
        .ok()
        .and_then(|s| s.trim().parse().ok())
        .unwrap_or(0);
    let mut results = String::new();
    for i in start..count {
        fs::write(dir.join("inflight"), i.to_string()).unwrap();
        let text = fs::read_to_string(dir.join(format!("case-{i}.tal"))).unwrap_or_default();
        let verdict = std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(move || pipeline(&text))
            .unwrap()
            .join()
            .unwrap_or_else(|_| Err("panic outside a stage".into()));
        let line = match verdict {
            Ok(()) => format!("{i}\tok\n"),
            Err(signature) => format!("{i}\tfinding\t{}\n", signature.replace(['\t', '\n'], " ")),
        };
        results.push_str(&line);
        fs::write(dir.join(format!("results-{start}")), &results).unwrap();
    }
    let _ = fs::remove_file(dir.join("inflight"));
}

/// Runs cases in worker processes; returns one verdict per case.
pub fn run_cases(dir: &Path, cases: &[String], per_case: Duration) -> Vec<Result<(), String>> {
    let _ = fs::remove_dir_all(dir);
    fs::create_dir_all(dir).unwrap();
    for (i, text) in cases.iter().enumerate() {
        fs::write(dir.join(format!("case-{i}.tal")), text).unwrap();
    }
    fs::write(dir.join("count"), cases.len().to_string()).unwrap();
    let mut verdicts: Vec<Option<Result<(), String>>> = vec![None; cases.len()];
    let mut start = 0;
    while start < cases.len() {
        fs::write(dir.join("start"), start.to_string()).unwrap();
        let _ = fs::remove_file(dir.join("inflight"));
        let mut child = Command::new(std::env::current_exe().unwrap())
            .args([
                "generated::fuzz_worker",
                "--exact",
                "--ignored",
                "--nocapture",
                "--test-threads",
                "1",
            ])
            .env("TALIA_GEN_FUZZ_WORKER", dir)
            .env("XDG_CACHE_HOME", dir.join("cache"))
            .env("RUST_BACKTRACE", "0")
            .stdin(Stdio::null())
            .stdout(fs::File::create(dir.join("worker.out")).unwrap())
            .stderr(fs::File::create(dir.join("worker.err")).unwrap())
            .spawn()
            .unwrap();
        let mut last = (String::new(), Instant::now());
        let mut hung = false;
        let status = loop {
            if let Some(status) = child.try_wait().unwrap() {
                break Some(status);
            }
            let inflight = fs::read_to_string(dir.join("inflight")).unwrap_or_default();
            if inflight != last.0 {
                last = (inflight, Instant::now());
            } else if last.1.elapsed() > per_case {
                let _ = child.kill();
                let _ = child.wait();
                hung = true;
                break None;
            }
            std::thread::sleep(Duration::from_millis(5));
        };
        let results = fs::read_to_string(dir.join(format!("results-{start}"))).unwrap_or_default();
        for line in results.lines() {
            let mut parts = line.splitn(3, '\t');
            let i: usize = parts.next().unwrap().parse().unwrap();
            verdicts[i] = Some(match parts.next() {
                Some("ok") => Ok(()),
                _ => Err(parts.next().unwrap_or("").to_string()),
            });
        }
        let clean = status.is_some_and(|s| s.success());
        if clean && fs::read_to_string(dir.join("inflight")).is_err() {
            assert_eq!(
                results.lines().count(),
                cases.len() - start,
                "the fuzz worker did not run every case: {}",
                fs::read_to_string(dir.join("worker.out")).unwrap_or_default()
            );
            break;
        }
        // The worker died or hung on the in-flight case.
        let inflight: usize = fs::read_to_string(dir.join("inflight"))
            .ok()
            .and_then(|s| s.trim().parse().ok())
            .unwrap_or(start);
        let stderr = fs::read_to_string(dir.join("worker.err")).unwrap_or_default();
        let signature = if hung {
            format!("hang (no progress in {}s)", per_case.as_secs())
        } else if let Some(sig) = panic_signature(&stderr) {
            format!("abort: {sig}")
        } else {
            format!("worker died: {:?}", status.and_then(|s| s.code()))
        };
        verdicts[inflight] = Some(Err(signature));
        start = inflight + 1;
    }
    verdicts.into_iter().map(|v| v.unwrap_or(Ok(()))).collect()
}

pub fn run_seed(
    cfg: &Config,
    seed: u64,
    sources: &[(String, String)],
    stats: &Stats,
    findings: &Findings,
    store: &std::sync::Mutex<Vec<String>>,
) {
    let cases = cases_for(seed, sources, cfg.mutants);
    let texts: Vec<String> = cases.iter().map(|c| c.text.clone()).collect();
    let dir = cfg.work.join(format!("seed{seed}"));
    let verdicts = run_cases(&dir, &texts, Duration::from_secs(cfg.timeout));
    stats.add("cases", cases.len() as u64);
    stats.add("worker batches", 1);
    let mut found = false;
    for (case, verdict) in cases.iter().zip(verdicts) {
        if let Err(signature) = verdict {
            found = true;
            let index = {
                let mut store = store.lock().unwrap();
                store.push(case.text.clone());
                store.len() - 1
            };
            findings.add(
                cfg,
                Finding {
                    seed,
                    form: "fuzz".into(),
                    signature,
                    detail: format!("input: {}", case.origin),
                    files: vec![("main.tal".into(), case.text.clone())],
                    base: vec![],
                    command: "parse, check, lower, view and fmt of main.tal in process".into(),
                    extra: vec![index.to_string()],
                },
            );
        }
    }
    if !found {
        let _ = fs::remove_dir_all(&dir);
    }
}

/// Line-then-token reduction of a crashing input, keeping its signature.
pub fn minimize_text(cfg: &Config, text: &str, signature: &str, index: usize) -> (String, usize) {
    let dir = cfg.work.join(format!("minimize-{index}"));
    let start = Instant::now();
    let mut runs = 0;
    let mut fails = |candidate: &str| {
        runs += 1;
        let verdict = run_cases(
            &dir,
            &[candidate.to_string()],
            Duration::from_secs(cfg.timeout),
        );
        matches!(&verdict[0], Err(s) if s == signature)
    };
    let mut current = text.to_string();
    // Lines, then tokens: drop chunks of decreasing size while the failure stays.
    for by_tokens in [false, true] {
        let units = |s: &str| -> Vec<String> {
            if by_tokens {
                printer::lex(s).into_iter().map(|t| t.text).collect()
            } else {
                s.split_inclusive('\n').map(str::to_string).collect()
            }
        };
        let mut chunk = units(&current).len().max(1) / 2;
        while chunk >= 1 && start.elapsed() < cfg.minimize_budget {
            let parts = units(&current);
            let mut i = 0;
            let mut reduced = false;
            while i < parts.len() && start.elapsed() < cfg.minimize_budget {
                let end = (i + chunk).min(parts.len());
                let candidate: String = parts[..i].concat() + &parts[end..].concat();
                if candidate.len() < current.len() && fails(&candidate) {
                    current = candidate;
                    reduced = true;
                    break;
                }
                i += chunk;
            }
            if !reduced {
                chunk /= 2;
            }
        }
    }
    let _ = fs::remove_dir_all(&dir);
    (current, runs)
}
