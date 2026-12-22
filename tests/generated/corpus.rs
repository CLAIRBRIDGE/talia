//! The findings corpus: the first
//! finding of every signature of a full generated-test run, minimized, in
//! `corpus/<test>/<NNN-slug>/` with a `case.json`. Each case is replayed
//! through the check its test used: the fuzz worker pipeline, the base and
//! rewritten form through native, or one engine against native with the run's
//! options. An `open` case must still show its signature; a `fixed` case must
//! not.

use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    },
    time::{Duration, Instant},
};

use serde_json::Value;

pub fn fixed_in_error(id: &str, value: Option<&str>) -> Option<String> {
    let value = value.unwrap_or("");
    let hex_run = |part: &str| part.len() >= 7 && part.bytes().all(|b| b.is_ascii_hexdigit());
    let (core, suffix) = value.split_once('-').unwrap_or((value, ""));
    let numbers: Vec<&str> = core.split('.').collect();
    let version = numbers.len() == 3
        && numbers
            .iter()
            .all(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
        && (!value.contains('-')
            || suffix.split('.').all(|part| {
                !part.is_empty()
                    && part.bytes().all(|b| b.is_ascii_alphanumeric())
                    && !hex_run(part)
            }));
    (hex_run(value) || !version).then(|| {
        format!(
            "{id}: fixed_in {value:?} must be the release that ships the fix, as Cargo.toml's version \
             (for example \"1.0.0-beta.1\"), not a commit"
        )
    })
}

use crate::generated::{
    engines,
    forms::Form,
    fuzz,
    harness::*,
    printer::SourceFile,
    rewrite::{self, check_native},
    seeds,
};

/// The failure modes of the findings corpus.
pub const MODES: [&str; 12] = [
    "wrong-verdict",
    "fmt-changes-meaning",
    "rewrite-changes-result",
    "tool-result-misread",
    "engine-rejects-emitted",
    "backend-rejects-valid",
    "compiler-crash",
    "rewrite-rejected",
    "fmt-refuses-valid",
    "report-naming",
    "cli-inconsistent",
    "solver-unknown",
];

const TESTS: [&str; 4] = [
    "crash_fuzz",
    "rewrite_forms_agree",
    "rewrite_repository_models",
    "engines_agree",
];

pub struct Case {
    pub id: String,
    pub dir: PathBuf,
    pub test: String,
    pub form: String,
    pub signature: String,
    pub fixed_in: Option<String>,
    pub replay: Value,
}

impl Case {
    pub fn engine(&self) -> Option<&str> {
        self.replay["engine"].as_str()
    }
}

pub fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/generated/corpus")
}

fn sorted_dirs(dir: &Path) -> Vec<PathBuf> {
    let mut dirs: Vec<PathBuf> = fs::read_dir(dir)
        .map(|entries| {
            entries
                .flatten()
                .map(|e| e.path())
                .filter(|p| p.is_dir())
                .collect()
        })
        .unwrap_or_default();
    dirs.sort();
    dirs
}

/// Every case, checked for a well-formed `case.json`.
pub fn load() -> Vec<Case> {
    let mut cases = Vec::new();
    for test_dir in sorted_dirs(&root()) {
        let test = test_dir.file_name().unwrap().to_string_lossy().to_string();
        // The cases of the instance tests have their own replay (`cell_corpus.rs`), and so have the cases of the
        // fuzz harness (`tools/talia-fuzz`, `just fuzz-replay`).
        if test == "instances" || test == "fuzz_diff" {
            continue;
        }
        assert!(
            TESTS.contains(&test.as_str()),
            "corpus: unknown test directory {test}"
        );
        for dir in sorted_dirs(&test_dir) {
            let name = dir.file_name().unwrap().to_string_lossy().to_string();
            let id = format!("{test}/{name}");
            let path = dir.join("case.json");
            let text = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{id}: case.json: {e}"));
            let json: Value =
                serde_json::from_str(&text).unwrap_or_else(|e| panic!("{id}: case.json: {e}"));
            let s = |key: &str| {
                json[key]
                    .as_str()
                    .unwrap_or_else(|| panic!("{id}: case.json needs a string \"{key}\""))
                    .to_string()
            };
            assert_eq!(s("id"), id, "{id}: \"id\" must match the directory");
            assert_eq!(s("test"), test, "{id}: \"test\" must match the directory");
            let mode = s("failure_mode");
            assert!(
                MODES.contains(&mode.as_str()),
                "{id}: failure_mode {mode:?} is not one of {MODES:?}"
            );
            s("root");
            let (form, signature) = (s("form"), s("signature"));
            let fixed_in = match s("status").as_str() {
                "open" => None,
                "fixed" => {
                    let value = json["fixed_in"].as_str();
                    if let Some(error) = fixed_in_error(&id, value) {
                        panic!("{error}");
                    }
                    value.map(str::to_string)
                }
                other => panic!("{id}: status {other:?} is not \"open\" or \"fixed\""),
            };
            cases.push(Case {
                id: id.clone(),
                dir,
                test: test.clone(),
                form,
                signature,
                fixed_in,
                replay: json["replay"].clone(),
            });
        }
    }
    cases
}

/// The `.tal` files under `dir`, by path relative to it.
fn read_files(dir: &Path) -> Vec<(String, String)> {
    fn walk(root: &Path, dir: &Path, out: &mut Vec<(String, String)>) {
        for path in sorted_dirs(dir) {
            walk(root, &path, out);
        }
        let mut files: Vec<PathBuf> = fs::read_dir(dir)
            .unwrap()
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.extension().is_some_and(|e| e == "tal"))
            .collect();
        files.sort();
        for path in files {
            let rel = path
                .strip_prefix(root)
                .unwrap()
                .to_string_lossy()
                .replace('\\', "/");
            out.push((rel, fs::read_to_string(&path).unwrap()));
        }
    }
    let mut out = Vec::new();
    walk(dir, dir, &mut out);
    assert!(!out.is_empty(), "no .tal files in {}", dir.display());
    out
}

/// Property kinds by name, from the declarations (what `prop_kind` reads
/// from the generated model).
fn property_kinds(text: &str) -> BTreeMap<String, &'static str> {
    let Ok(module) = talia::parser::parse_module("main.tal", text) else {
        return BTreeMap::new();
    };
    module
        .declarations
        .iter()
        .filter_map(|d| match &d.kind {
            talia::ast::DeclKind::Property(kind, _) => Some((
                d.name.clone(),
                match kind.as_str() {
                    "invariant" => "invariant",
                    "reach" => "reach",
                    _ => "temporal",
                },
            )),
            _ => None,
        })
        .collect()
}

pub enum Replay {
    /// The signatures the check reports now.
    Signatures(Vec<String>),
    /// A run went over the run limit or a job timed out.
    Inconclusive,
}

pub fn replay(cfg: &Config, case: &Case, work: &Path) -> Replay {
    let mut cfg = cfg.clone();
    if let Some(timeout) = case.replay["timeout"].as_u64() {
        cfg.timeout = timeout;
    }
    if let Some(length) = case.replay["length"].as_u64() {
        cfg.length = length as usize;
    }
    let cfg = &cfg;
    let signatures = match case.test.as_str() {
        "crash_fuzz" => {
            let text = fs::read_to_string(case.dir.join("main.tal")).unwrap();
            fuzz::run_cases(work, &[text], Duration::from_secs(cfg.timeout))
                .into_iter()
                .filter_map(Result::err)
                .collect()
        }
        "rewrite_forms_agree" => {
            // Stored files are the printer's text after `fmt`; formatting
            // them again repeats the harness's `fmt` step.
            let formatted = |dir: &str| {
                format_files(
                    read_files(&case.dir.join(dir))
                        .into_iter()
                        .map(|(path, text)| SourceFile { path, text })
                        .collect(),
                )
            };
            let form = Form::from_name(&case.form)
                .unwrap_or_else(|| panic!("{}: unknown form {}", case.id, case.form));
            let rendered = (case.form != "base").then(|| formatted("form"));
            rewrite::rendered_signatures(cfg, formatted("base"), rendered.map(|r| (&form, r)), work)
        }
        "rewrite_repository_models" => {
            let base = check_native(cfg, &work.join("base"), &read_files(&case.dir.join("base")));
            let mut out: Vec<String> = seeds::base_signature(&base).into_iter().collect();
            let files = read_files(&case.dir.join("form"));
            let (_, problems) =
                seeds::check_form(cfg, work, &base, &case.form, &files, case.form == "rename");
            out.extend(problems.into_iter().map(|p| p.0));
            out
        }
        "engines_agree" => {
            let files = read_files(&case.dir);
            let kinds = property_kinds(&files[0].1);
            let kind = |name: &str| {
                if name == "<structural>" {
                    "invariant"
                } else {
                    kinds.get(name).copied().unwrap_or("unknown")
                }
            };
            write_files(work, &files);
            let engine = case.engine().expect("an engine case names its engine");
            let filter = match (
                case.replay["property"].as_str(),
                case.replay["scenario"].as_str(),
            ) {
                (Some(p), Some(s)) => Some((p, s)),
                _ => None,
            };
            let (found, inconclusive) = engines::signatures(cfg, work, &kind, engine, filter);
            if inconclusive && !found.contains(&case.signature) {
                return Replay::Inconclusive;
            }
            found
        }
        other => panic!("{}: unknown test {other}", case.id),
    };
    Replay::Signatures(signatures)
}

/// The tool an engine case needs, and whether it is installed.
fn tool(engine: &str) -> (&'static str, bool) {
    match engine {
        "tlc" => ("Java/TLC", talia::trace::discover().is_ok()),
        "symbolic" => ("Z3", talia::symbolic::solver::discover().is_ok()),
        "apalache" => ("Apalache", talia::trace::discover_apalache().is_ok()),
        other => panic!("corpus: unknown engine {other}"),
    }
}

/// Replays the corpus (`with_engines`: also the engine cases, gated on their
/// tools) on at most three threads, and fails on any case whose status no
/// longer matches. `TALIA_GEN_CORPUS` keeps the cases whose id contains it.
pub fn run(test: &'static str, with_engines: bool) {
    let mut cfg = Config::from_env(test, 3);
    cfg.jobs = cfg.jobs.min(3);
    let filter = std::env::var("TALIA_GEN_CORPUS").unwrap_or_default();
    let mut cases: Vec<Case> = load()
        .into_iter()
        .filter(|c| c.id.contains(&filter))
        .filter(|c| with_engines || c.test != "engines_agree")
        .collect();
    let mut skipped = 0;
    if with_engines {
        let mut ready: BTreeMap<String, bool> = BTreeMap::new();
        for engine in cases.iter().filter_map(|c| c.engine()) {
            if !ready.contains_key(engine) {
                let (name, available) = tool(engine);
                let skip = crate::support::skip_without(
                    name,
                    available,
                    &format!("{test} ({engine} cases)"),
                );
                ready.insert(engine.to_string(), !skip);
            }
        }
        let before = cases.len();
        cases.retain(|c| c.engine().is_none_or(|e| ready[e]));
        skipped = before - cases.len();
    }
    eprintln!(
        "{test}: {} cases ({skipped} skipped for missing tools), {} workers",
        cases.len(),
        cfg.jobs
    );
    let started = Instant::now();
    let next = AtomicUsize::new(0);
    let results: Mutex<Vec<(usize, Result<String, String>)>> = Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for _ in 0..cfg.jobs.min(cases.len()) {
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn_scoped(scope, || {
                    loop {
                        let n = next.fetch_add(1, Ordering::SeqCst);
                        let Some(case) = cases.get(n) else {
                            break;
                        };
                        let work = cfg.work.join(case.id.replace('/', "-"));
                        let start = Instant::now();
                        let verdict = match replay(&cfg, case, &work) {
                            Replay::Inconclusive => Err(format!(
                                "case {} inconclusive: a run went over the run limit or a job timed out; rerun it",
                                case.id
                            )),
                            Replay::Signatures(found) => {
                                // A case is fixed only when nothing fails: a moved line in a
                                // panic message, or another open bug behind this one, still
                                // counts as failing.
                                let fails = !found.is_empty();
                                let same = found
                                    .iter()
                                    .any(|f| without_lines(f) == without_lines(&case.signature));
                                match (&case.fixed_in, fails) {
                                    (None, true) if same => Ok("open, still failing".to_string()),
                                    (None, true) => Ok(format!("open, still failing (changed: {found:?})")),
                                    (None, false) => Err(format!(
                                        "case {} no longer fails: mark it fixed (status fixed, fixed_in <version of the release with the fix>); signatures now: {found:?}",
                                        case.id
                                    )),
                                    (Some(_), false) => Ok("fixed, still passes".to_string()),
                                    (Some(version), true) => Err(format!(
                                        "case {} fails again (regression; fixed in {version}): {found:?}",
                                        case.id
                                    )),
                                }
                            }
                        };
                        let _ = fs::remove_dir_all(&work);
                        eprintln!(
                            "{test}: {} ({:.1}s): {}",
                            case.id,
                            start.elapsed().as_secs_f64(),
                            match &verdict {
                                Ok(s) => s.clone(),
                                Err(e) => format!("FAIL {e}"),
                            }
                        );
                        results.lock().unwrap().push((n, verdict));
                    }
                })
                .unwrap();
        }
    });
    let mut results = results.into_inner().unwrap();
    results.sort_by_key(|(n, _)| *n);
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut problems = Vec::new();
    for (_, verdict) in results {
        match verdict {
            Ok(status) => *counts.entry(status).or_default() += 1,
            Err(problem) => problems.push(problem),
        }
    }
    eprintln!(
        "{test}: {:.0}s; {counts:?}; {} problems; {skipped} skipped",
        started.elapsed().as_secs_f64(),
        problems.len()
    );
    assert!(
        problems.is_empty(),
        "{test}: {} of {} cases changed:\n{}",
        problems.len(),
        cases.len(),
        problems.join("\n")
    );
}

/// A signature without source line and column numbers (`src/check.rs:7152:13`
/// becomes `src/check.rs`), so a panic that only moved still matches its case.
fn without_lines(signature: &str) -> String {
    let mut out = String::with_capacity(signature.len());
    let mut rest = signature;
    while let Some(at) = rest.find(".rs:") {
        out.push_str(&rest[..at + 3]);
        let tail = &rest[at + 3..];
        let skip = tail
            .char_indices()
            .take_while(|(_, c)| *c == ':' || c.is_ascii_digit())
            .last()
            .map_or(0, |(i, c)| i + c.len_utf8());
        rest = &tail[skip..];
    }
    out.push_str(rest);
    out
}

#[cfg(test)]
mod tests {
    use super::fixed_in_error;

    #[test]
    fn fixed_in_takes_a_release_version_and_refuses_a_commit() {
        let table = include_str!("../fixtures/fixed_in_values.tsv");
        let mut counts = (0, 0);
        for line in table.lines() {
            let (kind, value) = line.split_once('\t').expect("kind<TAB>value");
            let error = fixed_in_error("c", Some(value));
            match kind {
                "valid" => {
                    assert_eq!(error, None, "{value:?}");
                    counts.0 += 1;
                }
                "refused" => {
                    let error = error.unwrap_or_else(|| panic!("{value:?} must be refused"));
                    assert!(
                        error.contains("not a commit") && error.contains("1.0.0-beta.1"),
                        "{error}"
                    );
                    counts.1 += 1;
                }
                other => panic!("{other:?} is not valid or refused"),
            }
        }
        assert!(counts.0 > 0 && counts.1 > 0, "{counts:?}");
        assert!(fixed_in_error("c", None).is_some());
    }
}
