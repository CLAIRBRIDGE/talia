use std::path::Path;

use crate::{
    cover::Features,
    diff::{ModelResult, Options, Scope},
    generated::{
        forms::{Form, forms_for},
        generator,
        harness::Outcome,
        rewrite::{Texts, base_signatures, compare_with, fmt_signatures, label, render_form},
    },
    oracle::{Class, Finding},
    run,
};

pub const LENGTH: usize = 5;
pub const FAMILY: &str = "rewrites";

fn class_of(signature: &str) -> Class {
    if signature.starts_with("crash") || signature.starts_with("fmt panics") {
        Class::Crash
    } else if signature.starts_with("fmt ") {
        Class::Fmt
    } else if signature.starts_with("hang") {
        Class::TimeLimit
    } else if signature.starts_with("internal error") {
        Class::ToolError
    } else if signature.starts_with("base rejected") {
        Class::Refused
    } else if signature.starts_with("base ") {
        Class::NoAnswer
    } else {
        Class::Rewrite
    }
}

fn run_label(form: &Form) -> String {
    if form.name() == "base" {
        "new native".into()
    } else {
        format!("new native form {}", label(form))
    }
}

fn pair_tallies(base: &Outcome, form: &Outcome, renames: bool) -> Vec<String> {
    match (base, form) {
        (Outcome::Rejected(_), Outcome::Rejected(_)) => {
            vec![crate::spec_forms::REFUSED_PAIRS.into()]
        }
        (Outcome::Report(ours, _), Outcome::Report(theirs, _)) => ours
            .iter()
            .filter(|job| matches!(job.actual.as_str(), "ToolError" | "Deadlock" | "Timeout"))
            .filter(|job| {
                theirs
                    .iter()
                    .any(|other| other.key(renames) == job.key(false) && other.actual == job.actual)
            })
            .map(|_| crate::spec_forms::ERROR_PAIRS.to_string())
            .collect(),
        _ => Vec::new(),
    }
}

pub struct FormFiles {
    pub name: String,
    pub run: String,
    pub files: Vec<(String, String)>,
}

pub fn forms_of(seed: u64) -> Vec<FormFiles> {
    let model = generator::generate(seed);
    forms_for(seed)
        .iter()
        .map(|form| FormFiles {
            name: form.name(),
            run: run_label(form),
            files: render_form(&model, form).0,
        })
        .collect()
}

pub fn evaluate(options: &Options, seed: u64, dir: &Path, scope: &Scope) -> ModelResult {
    let model = generator::generate(seed);
    let forms = forms_for(seed);
    let mut result = ModelResult {
        seed,
        accepted: false,
        features: Features::default(),
        shape: format!(
            "rewrites of generated model {seed}: {} forms",
            forms.len() - 1
        ),
        findings: Vec::new(),
        runs: Vec::new(),
        commands: Vec::new(),
        cut: false,
        tallies: Vec::new(),
    };
    result
        .features
        .add("family", "rewrites of equal forms".into());
    let push = |result: &mut ModelResult, run: &str, found: Vec<(String, String)>| {
        for (signature, detail) in found {
            result.findings.push(Finding {
                class: class_of(&signature),
                cause: signature,
                run: run.to_string(),
                detail,
            });
        }
    };
    let native = |result: &mut ModelResult, name: &str, files: &[(String, String)]| {
        let folder = dir.join(name.replace('+', "_"));
        let _ = std::fs::remove_dir_all(&folder);
        run::write_model(&folder, files);
        let done = run::run_engine(&options.new, &folder, "native", LENGTH, &options.limits);
        result.runs.push(format!("{} native", done.binary));
        result
            .commands
            .push(format!("(in {name}/) {}", done.command));
        done
    };
    let (base_files, base_issues) = render_form(&model, &forms[0]);
    let base = native(&mut result, "base", &base_files);
    if base.cut {
        result.cut = true;
        return result;
    }
    result.accepted = matches!(base.outcome, Outcome::Report(..));
    push(
        &mut result,
        "new native",
        fmt_signatures("base", &base_issues),
    );
    push(&mut result, "new native", base_signatures(&base.outcome));
    for form in &forms[1..] {
        let run_name = run_label(form);
        if let Scope::Only(only) = scope
            && *only != run_name
        {
            continue;
        }
        let (files, issues) = render_form(&model, form);
        let done = native(&mut result, &form.name(), &files);
        if done.cut {
            result.cut = true;
            return result;
        }
        result
            .tallies
            .extend(pair_tallies(&base.outcome, &done.outcome, form.renames()));
        let mut found = fmt_signatures(&form.name(), &issues);
        found.extend(compare_with(
            &base.outcome,
            &done.outcome,
            &label(form),
            form.renames(),
            Some(&Texts {
                base: &base_files,
                form: &files,
            }),
        ));
        for (signature, _) in &found {
            if signature.contains("with another error") {
                result.tallies.push(crate::spec_forms::ERROR_DIFFERS.into());
            } else if signature.contains("refused with another message") {
                result
                    .tallies
                    .push(crate::spec_forms::REFUSED_DIFFERS.into());
            }
        }
        let verdict = match (&base.outcome, found.is_empty()) {
            (Outcome::Report(..), true) => "same",
            (Outcome::Rejected(_), true) => "both refused",
            (_, true) => "base has no answer",
            (_, false) => "differs",
        };
        for transform in &form.transforms {
            result
                .features
                .add("rewrite", format!("{}: {verdict}", transform.name()));
        }
        result
            .features
            .add("layout", format!("{}: {verdict}", form.layout.name()));
        push(&mut result, &run_name, found);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::{Class, class_of};

    #[test]
    fn a_difference_of_a_form_is_its_own_class() {
        assert_eq!(
            class_of("inline: p Holds -> Counterexample"),
            Class::Rewrite
        );
        assert_eq!(
            class_of("split_star rejected: unknown name X"),
            Class::Rewrite
        );
        assert_eq!(
            class_of("inst_maps accepted while base is rejected: X"),
            Class::Rewrite
        );
        assert_eq!(class_of("fmt is not idempotent"), Class::Fmt);
    }

    #[test]
    fn a_fault_of_one_run_keeps_its_class() {
        assert_eq!(class_of("crash: panicked at X"), Class::Crash);
        assert_eq!(class_of("hang in rename"), Class::TimeLimit);
        assert_eq!(class_of("base rejected: X"), Class::Refused);
        assert_eq!(class_of("base p ToolError: X"), Class::NoAnswer);
    }
}
