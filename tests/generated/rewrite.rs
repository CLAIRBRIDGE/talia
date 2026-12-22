//! Rewrite tests: every form of a generated model must be
//! accepted when the base form is, and give the same native outcomes, state
//! counts and trace lengths.

use std::{path::Path, time::Duration};

use crate::generated::{
    forms::{Form, forms_for},
    generator,
    harness::*,
    minimize,
    model::{Model, PropKind},
    printer,
};

/// Printed and formatted files, and the files `fmt` had a problem with.
pub type Rendered = (Vec<(String, String)>, Vec<(String, FmtIssue)>);

pub fn render_form(model: &Model, form: &Form) -> Rendered {
    let m = form.apply(model);
    format_files(printer::render(&m, form.layout))
}

/// The memory budget of one native run, in MB (`TALIA_GEN_MEMORY_MB`, default 1536). A run of the long tests with
/// no limit held 28 GiB in one process (a repository model that the clock stops); the native engine moves its
/// data to disk at 3/4 of this budget.
pub fn memory_limit_mb() -> u64 {
    std::env::var("TALIA_GEN_MEMORY_MB")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(1536)
}

pub fn native_args(timeout: u64) -> Vec<String> {
    [
        "check",
        "main.tal",
        "--engine",
        "native",
        "--json",
        "--workers",
        "1",
        "--timeout",
    ]
    .iter()
    .map(|s| s.to_string())
    .chain(std::iter::once(timeout.to_string()))
    .chain(["--memory-limit".to_string(), memory_limit_mb().to_string()])
    .collect()
}

pub fn check_native(cfg: &Config, dir: &Path, files: &[(String, String)]) -> Outcome {
    write_files(dir, files);
    let args = native_args(cfg.timeout);
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    classify(&talia(
        dir,
        &args,
        Duration::from_secs(cfg.timeout * 2 + 30),
    ))
}

/// `fmt` problems; the signature leaves out the form and file, which the
/// finding records.
pub fn fmt_signatures(form: &str, issues: &[(String, FmtIssue)]) -> Vec<(String, String)> {
    issues
        .iter()
        .map(|(file, issue)| match issue {
            FmtIssue::Refused(message) => (
                format!("fmt refuses a valid file: {}", normalize(message)),
                format!("{form} {file}: {message}"),
            ),
            FmtIssue::NotIdempotent => (
                "fmt is not idempotent".to_string(),
                format!("{form} {file}"),
            ),
            FmtIssue::Panicked(message) => (
                format!("fmt panics: {message}"),
                format!("{form} {file}: {message}"),
            ),
        })
        .collect()
}

/// The part of a form's name that goes into signatures: the layout when it is
/// not a single file (a rejection there rarely depends on the rewrites), else
/// the rewrites.
pub fn label(form: &Form) -> String {
    if form.layout == crate::generated::printer::Layout::Single {
        form.name()
    } else {
        form.layout.name().to_string()
    }
}

/// Problems of the base form on its own.
pub fn base_signatures(base: &Outcome) -> Vec<(String, String)> {
    match base {
        Outcome::Crash(sig) => vec![(format!("crash: {sig}"), "in the base form".into())],
        Outcome::Hang => vec![("hang in base".into(), String::new())],
        Outcome::Rejected(message) if internal(message) => vec![(
            format!("internal error in base: {}", normalize(message)),
            message.clone(),
        )],
        Outcome::Rejected(message) => vec![(
            format!("base rejected: {}", normalize(message)),
            message.clone(),
        )],
        Outcome::Report(jobs, _) => jobs
            .iter()
            .filter(|j| matches!(j.actual.as_str(), "ToolError" | "Timeout"))
            .map(|j| {
                let error = j.error.clone().unwrap_or_default();
                (
                    format!(
                        "base {} {}: {}",
                        normalize(&j.property),
                        j.actual,
                        normalize(&error)
                    ),
                    error,
                )
            })
            .collect(),
    }
}

/// The files of the base form and of a form, for the exact comparison of their error texts.
pub struct Texts<'a> {
    pub base: &'a [(String, String)],
    pub form: &'a [(String, String)],
}

struct Place {
    file: String,
    line: usize,
    column: usize,
}

fn is_word_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

fn words_of(files: &[(String, String)]) -> std::collections::BTreeSet<String> {
    files
        .iter()
        .flat_map(|(_, text)| text.split(|c: char| !is_word_char(c)))
        .filter(|word| !word.is_empty())
        .map(str::to_string)
        .collect()
}

/// The names that the rename changed: a word of the base whose renamed form is a word of the form.
fn renamed_names(texts: &Texts) -> std::collections::BTreeSet<String> {
    let form = words_of(texts.form);
    words_of(texts.base)
        .into_iter()
        .filter(|word| form.contains(&printer::renamed(word)))
        .collect()
}

fn map_words(text: &str, map: impl Fn(&str) -> String) -> String {
    let mut out = String::new();
    let mut word = String::new();
    for c in text.chars().chain(std::iter::once(' ')) {
        if is_word_char(c) {
            word.push(c);
        } else {
            if !word.is_empty() {
                out.push_str(&map(&word));
                word.clear();
            }
            out.push(c);
        }
    }
    out.pop();
    out
}

/// The text with each `file.tal:line:column` taken out, and those places. The white space is one blank.
fn split_places(text: &str) -> (String, Vec<Place>) {
    let mut words: Vec<String> = Vec::new();
    let mut places = Vec::new();
    for token in text.split_whitespace() {
        let parsed = token.find(".tal").and_then(|_| {
            let colons: Vec<usize> = token.match_indices(':').map(|(at, _)| at).collect();
            colons.iter().rev().find_map(|first| {
                let rest = &token[first + 1..];
                let (line, tail) = rest.split_once(':')?;
                let digits = tail.chars().take_while(char::is_ascii_digit).count();
                let place = Place {
                    file: token[..*first].to_string(),
                    line: line.parse().ok()?,
                    column: tail[..digits].parse().ok()?,
                };
                token[..*first]
                    .contains(".tal")
                    .then(|| (place, tail[digits..].to_string()))
            })
        });
        match parsed {
            Some((place, tail)) => {
                places.push(place);
                words.push(format!("<loc>{tail}"));
            }
            None => words.push(token.to_string()),
        }
    }
    (words.join(" "), places)
}

fn line_of<'a>(files: &'a [(String, String)], file: &str, line: usize) -> Option<&'a str> {
    let text = &files.iter().find(|(path, _)| path == file)?.1;
    text.lines().nth(line.checked_sub(1)?)
}

/// Whether the two texts say the same; `name` is the label of the form. The base text goes forward through the
/// rename (with `texts`: exactly the names that the rename changed), the numbers stay, and for the plain rename,
/// which moves no text, the place is compared: the file, the line, and the column on a line that did not change.
/// Without `texts` a base word may stay or take the rename suffix, and no column is compared.
pub fn same_error(
    base: &str,
    form: &str,
    name: &str,
    renames: bool,
    texts: Option<&Texts>,
) -> bool {
    let (base_text, base_places) = split_places(base);
    let (form_text, form_places) = split_places(form);
    let same_words = match (renames, texts) {
        (false, _) => base_text == form_text,
        (true, Some(texts)) => {
            let renamed = renamed_names(texts);
            let forward = map_words(&base_text, |word| {
                if renamed.contains(word) {
                    printer::renamed(word)
                } else {
                    word.to_string()
                }
            });
            forward == form_text
        }
        (true, None) => base_text == map_words(&form_text, printer::unrenamed),
    };
    if !same_words {
        return false;
    }
    if name != "rename" {
        return true;
    }
    base_places.len() == form_places.len()
        && base_places.iter().zip(&form_places).all(|(ours, theirs)| {
            let unchanged = texts.is_some_and(|texts| {
                line_of(texts.base, &ours.file, ours.line).is_some_and(|line| {
                    line_of(texts.form, &theirs.file, theirs.line) == Some(line)
                })
            });
            ours.file == theirs.file
                && ours.line == theirs.line
                && (!unchanged || ours.column == theirs.column)
        })
}

/// Differences of one form from the base, without the files of the two forms (see `same_error`).
pub fn compare(
    base: &Outcome,
    outcome: &Outcome,
    name: &str,
    renames: bool,
) -> Vec<(String, String)> {
    compare_with(base, outcome, name, renames, None)
}

/// Differences of one form from the base.
pub fn compare_with(
    base: &Outcome,
    outcome: &Outcome,
    name: &str,
    renames: bool,
    texts: Option<&Texts>,
) -> Vec<(String, String)> {
    match (base, outcome) {
        (_, Outcome::Crash(sig)) => vec![(format!("crash: {sig}"), format!("in {name}"))],
        (_, Outcome::Hang) => vec![(format!("hang in {name}"), String::new())],
        (Outcome::Crash(_) | Outcome::Hang, _) => vec![],
        (Outcome::Report(..), Outcome::Rejected(message))
            if message.contains("is ambiguous here: the built-in") =>
        {
            // A moved function takes the name of a built-in: Talia asks for the qualified name, and the
            // rewriter does not write it. The rewrite does not apply to this model.
            vec![]
        }
        (Outcome::Report(..), Outcome::Rejected(message)) => vec![(
            format!("{name} rejected: {}", normalize(message)),
            message.clone(),
        )],
        (Outcome::Rejected(message), Outcome::Report(..)) => vec![(
            format!(
                "{name} accepted while base is rejected: {}",
                normalize(message)
            ),
            message.clone(),
        )],
        (Outcome::Rejected(base_message), Outcome::Rejected(message)) => {
            if same_error(base_message, message, name, renames, texts) {
                vec![]
            } else {
                vec![(
                    format!(
                        "{name}: refused with another message: {} -> {}",
                        normalize(base_message),
                        normalize(message)
                    ),
                    format!("base: {base_message}\nform: {message}"),
                )]
            }
        }
        (Outcome::Report(base_jobs, _), Outcome::Report(jobs, _)) => {
            let mut out = Vec::new();
            // `main.main` for spec `main`: compare the job anyway, report the name once.
            let unqualified = |s: &str| s.rsplit('.').next().unwrap_or(s).to_string();
            let mut renamed_jobs = false;
            for bj in base_jobs {
                let key = bj.key(false);
                let found = jobs.iter().find(|j| j.key(renames) == key).or_else(|| {
                    jobs.iter().find(|j| {
                        let (p, sc, sp) = j.key(renames);
                        p == key.0 && unqualified(&sc) == key.1 && unqualified(&sp) == key.2
                    })
                });
                let Some(fj) = found else {
                    out.push((
                        format!("{name}: job {} missing", normalize(&bj.property)),
                        format!("{key:?}"),
                    ));
                    continue;
                };
                if fj.key(renames) != key && !renamed_jobs {
                    renamed_jobs = true;
                    out.push((
                        format!(
                            "{name}: spec {} scenario {} reported as {} / {}",
                            normalize(&key.2),
                            normalize(&key.1),
                            normalize(&fj.spec),
                            normalize(&fj.scenario)
                        ),
                        format!("base {key:?}\nform {:?}", fj.key(renames)),
                    ));
                }
                let label = normalize(&bj.property);
                if bj.stopped_by_clock() || fj.stopped_by_clock() {
                    continue;
                }
                if bj.actual != fj.actual {
                    let error = fj.error.clone().unwrap_or_default();
                    out.push((
                        format!(
                            "{name}: {label} {} -> {}{}",
                            bj.actual,
                            fj.actual,
                            if error.is_empty() {
                                String::new()
                            } else {
                                format!(": {}", normalize(&error))
                            }
                        ),
                        format!("job {key:?}\nbase: {bj:?}\nform: {fj:?}"),
                    ));
                } else if matches!(bj.actual.as_str(), "Deadlock" | "ToolError" | "Timeout")
                    && !same_error(
                        bj.error.as_deref().unwrap_or(""),
                        fj.error.as_deref().unwrap_or(""),
                        name,
                        renames,
                        texts,
                    )
                {
                    out.push((
                        format!(
                            "{name}: {label} {} with another error: {} -> {}",
                            bj.actual,
                            normalize(bj.error.as_deref().unwrap_or("")),
                            normalize(fj.error.as_deref().unwrap_or(""))
                        ),
                        format!("job {key:?}\nbase: {bj:?}\nform: {fj:?}"),
                    ));
                } else if bj.states != fj.states {
                    out.push((
                        format!("{name}: {label} state count differs"),
                        format!("job {key:?}\nbase: {:?}\nform: {:?}", bj.states, fj.states),
                    ));
                } else if bj.steps != fj.steps {
                    out.push((
                        format!("{name}: {label} trace length differs"),
                        format!("job {key:?}\nbase: {:?}\nform: {:?}", bj.steps, fj.steps),
                    ));
                }
            }
            for fj in jobs {
                let (p, sc, sp) = fj.key(renames);
                let known = base_jobs.iter().any(|bj| {
                    let key = bj.key(false);
                    key.0 == p && key.1 == unqualified(&sc) && key.2 == unqualified(&sp)
                });
                let repeats_base_failure =
                    matches!(fj.actual.as_str(), "Deadlock" | "ToolError" | "Timeout")
                        && base_jobs.iter().any(|bj| {
                            bj.actual == fj.actual
                                && normalize(bj.error.as_deref().unwrap_or(""))
                                    == normalize(fj.error.as_deref().unwrap_or(""))
                        });
                if !known && fj.actual != "Holds" && !repeats_base_failure && !fj.stopped_by_clock()
                {
                    out.push((
                        format!(
                            "{name}: added job {} is {}: {}",
                            normalize(&fj.property),
                            fj.actual,
                            normalize(fj.error.as_deref().unwrap_or(""))
                        ),
                        format!("{fj:?}"),
                    ));
                }
            }
            out
        }
    }
}

#[test]
fn a_matched_job_with_another_error_text_is_a_difference() {
    let job = |error: &str| Job {
        property: "target".into(),
        scenario: "main".into(),
        spec: "main".into(),
        actual: "ToolError".into(),
        states: None,
        steps: None,
        error: Some(error.to_string()),
        engine: "native".into(),
    };
    let report = |error: &str| Outcome::Report(vec![job(error)], serde_json::Value::Null);
    let file = |text: &str| vec![("main.tal".to_string(), text.to_string())];
    let base_files = file("state v: 0..3\ninit {\n  v = 0\n}\n");
    let form_files = file("state v_rn: 0..3\ninit {\n  v_rn = 0\n}\n");
    let texts = Texts {
        base: &base_files,
        form: &form_files,
    };
    let differs = |base: &str, form: &str, name: &str, renames: bool| {
        !compare_with(&report(base), &report(form), name, renames, Some(&texts)).is_empty()
    };
    let base = "Talia main.tal:3:4: v is 4, outside its declared range 0..3";
    let renamed = "Talia main.tal:3:9: v_rn is 4, outside its declared range 0..3";
    assert!(!differs(base, renamed, "rename", true));
    assert!(differs(
        base,
        "Talia main.tal:3:9: v is 4, outside its declared range 0..3",
        "rename",
        true
    ));
    assert!(differs(
        base,
        "Talia main.tal:3:9: u_rn is 4, outside its declared range 0..3",
        "rename",
        true
    ));
    assert!(differs(
        base,
        "Talia main.tal:3:9: v_rn is 5, outside its declared range 0..3",
        "rename",
        true
    ));
    assert!(differs(
        base,
        "Talia main.tal:1:9: v_rn is 4, outside its declared range 0..3",
        "rename",
        true
    ));
    assert!(differs(
        base,
        "Talia main.tal:3:4: map lookup key is absent",
        "rename",
        true
    ));
    let on_init = "Talia main.tal:2:1: v is 4, outside its declared range 0..3";
    assert!(!differs(
        on_init,
        "Talia main.tal:2:1: v_rn is 4, outside its declared range 0..3",
        "rename",
        true
    ));
    assert!(differs(
        on_init,
        "Talia main.tal:2:3: v_rn is 4, outside its declared range 0..3",
        "rename",
        true
    ));
    assert!(!differs(
        base,
        "Talia lib.tal:7:2: v is 4, outside its declared range 0..3",
        "split_star",
        false
    ));
    assert!(differs(
        base,
        "Talia lib.tal:7:2: v is 5, outside its declared range 0..3",
        "split_star",
        false
    ));
    let refused = |message: &str| Outcome::Rejected(message.to_string());
    let one = refused("main.tal:1:1: unknown name limit");
    let two = refused("main.tal:1:1: unknown name bound");
    assert_eq!(compare(&one, &two, "split_star", false).len(), 1);
    let moved = refused("lib.tal:4:2: unknown name limit");
    assert!(compare(&one, &moved, "split_star", false).is_empty());
}

#[test]
fn added_refinement_job_does_not_repeat_a_base_failure() {
    let job = |property: &str, actual: &str, error: Option<&str>| Job {
        property: property.into(),
        scenario: "main".into(),
        spec: "main".into(),
        actual: actual.into(),
        states: None,
        steps: None,
        error: error.map(str::to_string),
        engine: "native".into(),
    };
    let base = Outcome::Report(
        vec![job("behavior", "Deadlock", None)],
        serde_json::Value::Null,
    );
    let form = Outcome::Report(
        vec![
            job("behavior", "Deadlock", None),
            job("target", "Deadlock", None),
        ],
        serde_json::Value::Null,
    );
    assert!(compare(&base, &form, "inst_maps", false).is_empty());

    let changed = Outcome::Report(
        vec![
            job("behavior", "Deadlock", None),
            job("target", "ToolError", Some("new failure")),
        ],
        serde_json::Value::Null,
    );
    assert_eq!(compare(&base, &changed, "inst_maps", false).len(), 1);
}

/// Every failure signature of `form` on `model` (the base form when `form` is base).
pub fn signatures(cfg: &Config, model: &Model, form: &Form, dir: &Path) -> Vec<String> {
    let base = render_form(model, &Form::base());
    let rendered = (form.name() != "base").then(|| render_form(model, form));
    rendered_signatures(cfg, base, rendered.map(|r| (form, r)), dir)
}

/// `signatures` on files already printed and formatted: the base form's and,
/// unless the form is base, the form's. The corpus replays its cases with this.
pub fn rendered_signatures(
    cfg: &Config,
    (base_files, base_issues): Rendered,
    form: Option<(&Form, Rendered)>,
    dir: &Path,
) -> Vec<String> {
    let base = check_native(cfg, &dir.join("base"), &base_files);
    let mut out: Vec<String> = fmt_signatures("base", &base_issues)
        .into_iter()
        .map(|(s, _)| s)
        .collect();
    let Some((form, (files, issues))) = form else {
        out.extend(base_signatures(&base).into_iter().map(|(s, _)| s));
        return out;
    };
    out.extend(
        fmt_signatures(&form.name(), &issues)
            .into_iter()
            .map(|(s, _)| s),
    );
    let outcome = check_native(cfg, &dir.join("form"), &files);
    out.extend(
        compare_with(
            &base,
            &outcome,
            &label(form),
            form.renames(),
            Some(&Texts {
                base: &base_files,
                form: &files,
            }),
        )
        .into_iter()
        .map(|(s, _)| s),
    );
    out
}

pub fn run_seed(cfg: &Config, seed: u64, stats: &Stats, findings: &Findings) {
    let model = generator::generate(seed);
    let forms = forms_for(seed);
    let dir = cfg.work.join(format!("seed{seed}"));
    let (base_files, base_issues) = render_form(&model, &forms[0]);
    let base = check_native(cfg, &dir.join("base"), &base_files);
    stats.add("models", 1);
    stats.add("native runs", 1);
    match &base {
        Outcome::Report(jobs, _) => {
            stats.add("models accepted", 1);
            stats.add("jobs (base)", jobs.len() as u64);
            for j in jobs {
                stats.add(&format!("base outcome {}", j.actual), 1);
            }
        }
        Outcome::Rejected(_) => stats.add("models rejected", 1),
        _ => {}
    }
    let mut found = 0;
    let base_command = format!("{} {}", talia_bin(), native_args(cfg.timeout).join(" "));
    // A form repeating a problem of the base form is not a new finding.
    let base_fmt_issue = !base_issues.is_empty();
    let base_crash = match &base {
        Outcome::Crash(sig) => Some(sig.clone()),
        _ => None,
    };
    for (signature, detail) in fmt_signatures("base", &base_issues)
        .into_iter()
        .chain(base_signatures(&base))
    {
        found += 1;
        findings.add(
            cfg,
            Finding {
                seed,
                form: "base".into(),
                signature,
                detail: format!("{detail}\nbase: {}", base.label()),
                files: base_files.clone(),
                base: vec![],
                command: base_command.clone(),
                extra: vec![],
            },
        );
    }
    for form in &forms[1..] {
        let (files, issues) = render_form(&model, form);
        let outcome = check_native(cfg, &dir.join(form.name()), &files);
        stats.add("forms", 1);
        stats.add("native runs", 1);
        stats.add(&format!("form {}", form.layout.name()), 1);
        let mut problems = if base_fmt_issue {
            if !issues.is_empty() {
                stats.add("fmt issues repeating the base form's", 1);
            }
            vec![]
        } else {
            fmt_signatures(&form.name(), &issues)
        };
        match (&base_crash, &outcome) {
            (Some(b), Outcome::Crash(f)) if b == f => {
                stats.add("crashes repeating the base form's", 1);
            }
            _ => problems.extend(compare_with(
                &base,
                &outcome,
                &label(form),
                form.renames(),
                Some(&Texts {
                    base: &base_files,
                    form: &files,
                }),
            )),
        }
        for (signature, detail) in problems {
            found += 1;
            findings.add(
                cfg,
                Finding {
                    seed,
                    form: form.name(),
                    signature,
                    detail: format!(
                        "{detail}\nbase: {}\nform: {}",
                        base.label(),
                        outcome.label()
                    ),
                    files: files.clone(),
                    base: base_files.clone(),
                    command: base_command.clone(),
                    extra: vec![],
                },
            );
        }
    }
    if found == 0 {
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// Minimizes the finding at `index`; returns the files of the minimized
/// failing form (and of its base) and a note.
pub fn minimize_finding(
    cfg: &Config,
    findings: &Findings,
    index: usize,
) -> Option<(Vec<(String, String)>, String)> {
    let (seed, form_name, signature) =
        findings.with(index, |f| (f.seed, f.form.clone(), f.signature.clone()));
    let model = generator::generate(seed);
    let form = forms_for(seed)
        .into_iter()
        .find(|f| f.name() == form_name)?;
    let dir = cfg.work.join(format!("minimize-{index}"));
    let fails = |m: &Model| signatures(cfg, m, &form, &dir).contains(&signature);
    let result = minimize::minimize(&model, &fails, cfg.minimize_budget);
    let _ = std::fs::remove_dir_all(&dir);
    let mut files: Vec<(String, String)> = render_form(&result.model, &form)
        .0
        .into_iter()
        .map(|(p, t)| (format!("form/{p}"), t))
        .collect();
    if form.name() != "base" {
        files.extend(
            render_form(&result.model, &Form::base())
                .0
                .into_iter()
                .map(|(p, t)| (format!("base/{p}"), t)),
        );
    }
    Some((
        files,
        format!(
            "{} edits kept of {} tried in {:.0}s",
            result.steps, result.tries, result.secs
        ),
    ))
}

/// The kind of a generated property by name, for engine comparisons.
pub fn prop_kind(model: &Model, name: &str) -> &'static str {
    if name == "<structural>" {
        return "invariant";
    }
    match model.props.iter().find(|p| p.name == name).map(|p| &p.kind) {
        Some(PropKind::Invariant) => "invariant",
        Some(PropKind::Reach) => "reach",
        Some(_) => "temporal",
        None => "unknown",
    }
}
