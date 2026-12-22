use std::path::Path;

use crate::{
    diff::{ModelResult, Options, Scope},
    forms_text::{self, Files, TextForm},
    generated::harness::Outcome,
    mask::{mask, names_of},
    oracle::{self, Class, Finding, Job, jobs_of},
    run::{self, EngineRun},
    same_text,
    spec::ModelSpec,
};

pub const ENGINES_EVERY: u64 = 5;
pub const APALACHE_EVERY: u64 = 20;

fn run_label(engine: &str, form: &str) -> String {
    format!("new {engine} form {form}")
}

fn first_line(text: &str) -> &str {
    text.lines().next().unwrap_or("")
}

fn shown(text: &str, names: &[String]) -> String {
    mask(first_line(text), names)
}

pub type Found = (Class, String, String);

pub const ERROR_PAIRS: &str = "matched jobs that end in an error on both sides";
pub const ERROR_DIFFERS: &str = "of those, with another error text";
pub const REFUSED_PAIRS: &str = "both refused";
pub const REFUSED_DIFFERS: &str = "of those, with another message";

pub fn compare(
    base: &Outcome,
    base_files: &Files,
    form: &TextForm,
    outcome: &Outcome,
    names: &[String],
    tallies: &mut Vec<String>,
) -> Vec<Found> {
    let kind = forms_text::kind(&form.name);
    let form_names = names_of(&form.files);
    let rewrite = |text: String| (Class::Rewrite, format!("{kind}: {text}"), String::new());
    let both = |base_text: &str, form_text: &str| {
        format!("base:\n{base_text}\nform {}:\n{form_text}", form.name)
    };
    let (base_jobs, jobs) = match (base, outcome) {
        (_, Outcome::Crash(signature)) => {
            return vec![(
                Class::Crash,
                format!("{kind}: crash: {}", mask(signature, names)),
                signature.clone(),
            )];
        }
        (_, Outcome::Hang) => {
            return vec![(
                Class::TimeLimit,
                format!("{kind}: stopped from outside, long after --timeout"),
                String::new(),
            )];
        }
        (Outcome::Crash(_) | Outcome::Hang, _) => {
            return Vec::new();
        }
        (Outcome::Rejected(ours), Outcome::Rejected(theirs)) => {
            tallies.push(REFUSED_PAIRS.into());
            if same_text::same(ours, theirs, base_files, form, true) {
                return Vec::new();
            }
            tallies.push(REFUSED_DIFFERS.into());
            return vec![(
                Class::Rewrite,
                format!(
                    "{kind}: both are refused, with another message: {} | {}",
                    shown(ours, names),
                    shown(theirs, &form_names)
                ),
                both(ours, theirs),
            )];
        }
        (Outcome::Report(..), Outcome::Rejected(message)) => {
            let line = mask(first_line(message), &names_of(&form.files));
            return vec![(
                Class::Rewrite,
                format!("{kind}: the form is refused: {line}"),
                message.clone(),
            )];
        }
        (Outcome::Rejected(message), Outcome::Report(..)) => {
            let line = mask(first_line(message), names);
            return vec![rewrite(format!(
                "the form is accepted and the base is refused: {line}"
            ))];
        }
        (Outcome::Report(_, base), Outcome::Report(_, report)) => (jobs_of(base), jobs_of(report)),
    };
    let mut out = Vec::new();
    let mut matched = vec![false; jobs.len()];
    let key = |job: &Job, property: &str| (property.to_string(), job.scenario.clone());
    for ours in &base_jobs {
        let wanted = key(ours, &form.job_name(&ours.property));
        let in_module = form
            .job_name_in_module(&ours.property)
            .map(|name| key(ours, &name));
        let found = jobs.iter().position(|j| {
            let theirs = key(j, &j.property);
            theirs == wanted || Some(&theirs) == in_module.as_ref()
        });
        let Some(at) = found else {
            out.push(rewrite("a job of the base has no job in the form".into()));
            continue;
        };
        matched[at] = true;
        let theirs = &jobs[at];
        let text = |job: &Job| -> String {
            if job.error.is_empty() {
                job.reason.clone()
            } else {
                job.error.clone()
            }
        };
        let in_error =
            |job: &Job| matches!(job.actual.as_str(), "ToolError" | "Deadlock" | "Timeout");
        if ours.actual != theirs.actual {
            out.push(rewrite(format!(
                "{} in the base, {} in the form",
                ours.actual, theirs.actual
            )));
        } else if in_error(ours) {
            tallies.push(ERROR_PAIRS.into());
            let (base_text, form_text) = (text(ours), text(theirs));
            if !same_text::same(&base_text, &form_text, base_files, form, false) {
                tallies.push(ERROR_DIFFERS.into());
                out.push((
                    Class::Rewrite,
                    format!(
                        "{kind}: {} on both sides, with another error: {} | {}",
                        ours.actual,
                        shown(&base_text, names),
                        shown(&form_text, &form_names)
                    ),
                    both(&base_text, &form_text),
                ));
            }
        } else if ours.transitions != theirs.transitions {
            out.push(rewrite("the same verdict with another trace length".into()));
        } else if ours.states != theirs.states {
            out.push(rewrite(
                "the same verdict with another count of states".into(),
            ));
        }
    }
    let whole_error = base_jobs
        .iter()
        .find(|job| job.property == "<structural>" && job.actual == "ToolError")
        .map(|job| job.actual.clone());
    for (job, _) in jobs.iter().zip(&matched).filter(|(_, m)| !**m) {
        if job.property.contains("target.") {
            continue;
        }
        if job.property.ends_with("target") && whole_error.as_deref() == Some(&job.actual) {
            continue;
        }
        if !matches!(job.actual.as_str(), "Holds" | "Witness") {
            out.push(rewrite(format!(
                "a job that only the form has is {}",
                job.actual
            )));
        }
    }
    out.sort();
    out.dedup();
    out
}

fn fmt_findings(form: &str, files: &Files) -> Vec<Found> {
    let mut out = Vec::new();
    for (path, text) in files {
        let Ok(once) = talia::format::format_checked(path, text) else {
            continue;
        };
        match talia::format::format_checked(path, &once) {
            Ok(twice) if twice == once => {}
            Ok(_) => out.push((
                Class::Fmt,
                format!("{form}: fmt is not idempotent"),
                path.clone(),
            )),
            Err(_) => out.push((
                Class::Fmt,
                format!("{form}: fmt refuses its own output"),
                path.clone(),
            )),
        }
    }
    out.dedup();
    out
}

pub fn form_files(spec: &ModelSpec, run: &str) -> Option<(String, Files)> {
    let name = run.split(" form ").nth(1)?;
    forms_text::forms(&spec.files())
        .into_iter()
        .find(|form| form.name == name)
        .map(|form| (form.name, form.files))
}

pub fn evaluate(
    options: &Options,
    spec: &ModelSpec,
    seed: u64,
    dir: &Path,
    scope: &Scope,
) -> ModelResult {
    let files = spec.files();
    let names = names_of(&files);
    let family = spec.family_name();
    let mut result = ModelResult {
        seed,
        accepted: false,
        features: spec.features(),
        shape: spec.shape(),
        findings: Vec::new(),
        runs: Vec::new(),
        commands: Vec::new(),
        cut: false,
        tallies: Vec::new(),
    };
    let only = match scope {
        Scope::Only(run) => Some(run.as_str()),
        Scope::All { .. } => None,
    };
    let engines: Vec<&str> = ["tlc", "symbolic", "apalache"]
        .into_iter()
        .filter(|engine| options.engines.iter().any(|e| e == engine))
        .filter(|engine| {
            let every = if *engine == "apalache" {
                APALACHE_EVERY
            } else {
                ENGINES_EVERY
            };
            match only {
                Some(run) => run.starts_with(&format!("new {engine} ")),
                None => seed.is_multiple_of(every),
            }
        })
        .collect();
    let go = |result: &mut ModelResult, name: &str, files: &Files, engine: &str| -> EngineRun {
        let folder = dir.join(name.replace('@', "_"));
        if engine == "native" {
            let _ = std::fs::remove_dir_all(&folder);
            run::write_model(&folder, files);
        }
        let done = run::run_engine(
            &options.new,
            &folder,
            engine,
            spec.length(),
            &options.limits,
        );
        result.runs.push(format!("{} {}", done.binary, done.engine));
        result
            .commands
            .push(format!("(in {name}/) {}", done.command));
        done
    };
    let push = |result: &mut ModelResult, run: String, found: Vec<Found>| {
        for (class, cause, detail) in found {
            result.findings.push(Finding {
                class,
                cause,
                run: run.clone(),
                detail,
            });
        }
    };
    let base = go(&mut result, "base", &files, "native");
    if base.cut {
        result.cut = true;
        return result;
    }
    result.accepted = matches!(base.outcome, Outcome::Report(..));
    if let Outcome::Rejected(message) = &base.outcome {
        result
            .findings
            .extend(crate::range_name::instance_path_in_refusal(
                message,
                &files,
                "new native",
            ));
    }
    if let Outcome::Report(_, report) = &base.outcome {
        result.findings.extend(crate::range_name::unwritten_names(
            &jobs_of(report),
            &names,
            "new native",
        ));
    }
    push(
        &mut result,
        "new native".into(),
        fmt_findings("base", &files),
    );
    let mut all = vec![(None, files.clone(), base)];
    for form in forms_text::forms(&files) {
        let wanted = |engine: &str| only.is_none_or(|run| run == run_label(engine, &form.name));
        if only.is_some()
            && !["native", "tlc", "symbolic", "apalache"]
                .iter()
                .any(|e| wanted(e))
        {
            continue;
        }
        let done = go(&mut result, &form.name, &form.files, "native");
        if done.cut {
            result.cut = true;
            return result;
        }
        let (_, _, base) = &all[0];
        let mut found = compare(
            &base.outcome,
            &files,
            &form,
            &done.outcome,
            &names,
            &mut result.tallies,
        );
        found.extend(fmt_findings(forms_text::kind(&form.name), &form.files));
        let verdict = match (&base.outcome, found.is_empty()) {
            (Outcome::Report(..), true) => "same",
            (Outcome::Rejected(_), true) => "both refused",
            (_, true) => "base has no answer",
            (_, false) => "differs",
        };
        let value = format!("{family}: {}: {verdict}", forms_text::kind(&form.name));
        result.features.add("rewrite", value);
        if wanted("native") {
            push(&mut result, run_label("native", &form.name), found);
            if let Outcome::Rejected(message) = &done.outcome {
                result
                    .findings
                    .extend(crate::range_name::instance_path_in_refusal(
                        message,
                        &form.files,
                        &run_label("native", &form.name),
                    ));
            }
            if let Outcome::Report(_, report) = &done.outcome {
                result.findings.extend(crate::range_name::unwritten_names(
                    &jobs_of(report),
                    &names_of(&form.files),
                    &run_label("native", &form.name),
                ));
            }
        }
        all.push((Some(form.name.clone()), form.files, done));
    }
    for (form, files, native) in &all {
        let Outcome::Report(_, report) = &native.outcome else {
            continue;
        };
        let native_jobs = jobs_of(report);
        let name = form.as_deref().unwrap_or("base");
        let form_names = names_of(files);
        for engine in &engines {
            let label = match form {
                Some(form) => run_label(engine, form),
                None => format!("new {engine}"),
            };
            if only.is_some_and(|run| run != label) {
                continue;
            }
            let done = go(&mut result, name, files, engine);
            if done.cut {
                result.cut = true;
                return result;
            }
            let kind = forms_text::kind(name);
            result.features.add(
                "rewrite, other engines",
                format!("{family}: {kind}: {engine}"),
            );
            for mut finding in
                oracle::against_native(&native_jobs, &done, spec.length(), &form_names)
            {
                finding.run = label.clone();
                result.findings.push(finding);
            }
        }
    }
    result
}
