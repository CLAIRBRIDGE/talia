use super::listed::{
    component_regressions, fault_models, guard_regressions, implication_models,
    second_path_regressions,
};
use super::*;
use crate::support;
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering},
    },
};

const Z3_UNKNOWN_BEFORE_KNOWN_KEYS: &[&str] = &[
    "Strong-domLarger-frameAll-guardPath-secondNone-Refines-KeepsEnabled",
    "Weak-domEqual-frameOnChanged-guardInner-secondGuardedOff-Refines-KeepsEnabled",
    "Weak-domEqual-frameOnChanged-guardNestedOuter-secondSameEffect-Refines-KeepsEnabled",
    "Weak-domEqual-frameOnChanged-guardNestedOuter-secondOtherValue-Refines-KeepsEnabled",
    "Weak-domLarger-frameAll-guardNestedOuter-secondNone-Refines-KeepsEnabled",
    "Weak-domLarger-frameAll-guardNestedInner-secondNone-Refines-KeepsEnabled",
    "Weak-domLarger-frameNoChangeBranch-guardInner-secondNone-Refines-KeepsEnabled",
    "Weak-domLarger-frameNoChangeBranch-guardNestedOuter-secondNone-Refines-KeepsEnabled",
    "Strong-domEqual-frameAll-guardInner-secondGuardedOff-Refines-KeepsEnabled",
    "Strong-domEqual-frameAll-guardInline-secondGuardedOff-Refines-KeepsEnabled",
    "Strong-domEqual-frameAll-guardPath-secondGuardedOff-Refines-KeepsEnabled",
    "Strong-domEqual-frameAll-guardNestedOuter-secondSameEffect-Refines-NeverEnabled",
    "Strong-domLarger-frameAll-guardInline-secondNone-Refines-KeepsEnabled",
    "Strong-domLarger-frameOnChanged-guardInner-secondGuardedOff-Refines-KeepsEnabled",
    "Strong-domLarger-frameOnChanged-guardNestedInner-secondNone-Refines-KeepsEnabled",
    "Strong-domLarger-frameOnChanged-guardNestedInner-secondSameEffect-Refines-KeepsEnabled",
    "Strong-domLarger-frameNoChangeBranch-guardNestedOuter-secondOtherValue-Refines-KeepsEnabled",
    "Strong-domLarger-frameNoChangeBranch-guardNestedInner-secondSameEffect-Refines-NeverEnabled",
    "Strong-domLarger-frameNoChangeBranch-guardNestedInner-secondSameEffect-Refines-KeepsEnabled",
];

const FAIRNESS_JOBS: [&str; 3] = ["reaches", "a.fairness", "liveness"];

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Report {
    pub(super) code: Option<i32>,
    pub(super) jobs: BTreeMap<String, String>,
    pub(super) failure: Option<String>,
}

pub(super) fn run_engine(directory: &Path, engine: &str) -> Report {
    let binary = std::env::var_os("TALIA_FAIR_MATRIX_BIN")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_talia").into());
    let output = Command::new(binary)
        .arg("check")
        .arg(directory.join("model.tal"))
        .args(["--engine", engine, "--json", "--timeout", "120"])
        .args(["--memory-limit", "700"])
        .args(match engine {
            "symbolic" => &["--length", "12"][..],
            "tlc" => &["--workers", "1"][..],
            _ => &[][..],
        })
        .output()
        .unwrap();
    let code = output.status.code();
    match serde_json::from_slice::<serde_json::Value>(&output.stdout) {
        Ok(report) => Report {
            code,
            jobs: report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .map(|job| {
                    (
                        job["property"].as_str().unwrap().to_string(),
                        job["actual"].as_str().unwrap().to_string(),
                    )
                })
                .collect(),
            failure: None,
        },
        Err(_) => Report {
            code,
            jobs: BTreeMap::new(),
            failure: Some(String::from_utf8_lossy(&output.stderr).into_owned()),
        },
    }
}

fn rule(case: &Case) -> &'static str {
    let (holds, fails) = ("Holds", "Counterexample");
    let always_enabled = case.second == Second::SameEffect
        && case.guard != Guard::Inner
        && matches!(
            case.frame,
            Frame::All | Frame::OnChanged | Frame::NoChangeBranch
        );
    if always_enabled {
        return match (case.shape, case.run) {
            (Shape::Plain, _) => holds,
            (Shape::Refines, Run::Takes) if case.domain != Domain::Larger => holds,
            (Shape::Refines, _) => fails,
        };
    }
    match case.shape {
        Shape::Plain => {
            if case.frame == Frame::OnKept {
                return fails;
            }
            match case.run {
                Run::Takes | Run::KeepsEnabled => holds,
                Run::NeverEnabled => fails,
                Run::Toggles if case.strength == Strength::Strong => holds,
                Run::Toggles => fails,
            }
        }
        Shape::Refines => {
            if case.frame == Frame::OnKept {
                return holds;
            }
            match case.run {
                Run::Takes if case.domain == Domain::Larger => fails,
                Run::Takes if case.frame == Frame::OnOneBranch => fails,
                Run::Takes | Run::NeverEnabled => holds,
                Run::KeepsEnabled => fails,
                Run::Toggles if case.strength == Strength::Strong => fails,
                Run::Toggles => holds,
            }
        }
    }
}

fn differences(model: &Model, tlc: &Report, native: &Report, z3: &Report) -> Vec<String> {
    let mut output = Vec::new();
    for (engine, report) in [("tlc", tlc), ("native", native), ("z3", z3)] {
        if let Some(failure) = &report.failure {
            output.push(format!("{engine}: no report: {failure}"));
        }
    }
    if !output.is_empty() {
        return output;
    }
    for (property, reference) in &tlc.jobs {
        if FAIRNESS_JOBS.contains(&property.as_str()) && reference != model.expected {
            output.push(format!(
                "{property}: tlc {reference}, definition {}",
                model.expected
            ));
        }
        if native.jobs.get(property) != Some(reference) {
            output.push(format!(
                "{property}: tlc {reference}, native {:?}",
                native.jobs.get(property)
            ));
        }
        let symbolic = z3.jobs.get(property).map(String::as_str);
        let same = match symbolic {
            Some("BoundedHolds") => reference == "Holds",
            Some(result) => result == reference,
            None => false,
        };
        if !same {
            output.push(format!("{property}: tlc {reference}, z3 {symbolic:?}"));
        }
    }
    for (engine, report) in [("native", native), ("z3", z3)] {
        for property in report.jobs.keys() {
            if !tlc.jobs.contains_key(property) {
                output.push(format!("{property}: on {engine} only"));
            }
        }
        if report.code != tlc.code {
            output.push(format!(
                "exit: tlc {:?}, {engine} {:?}",
                tlc.code, report.code
            ));
        }
    }
    output
}

pub(super) fn write_model(root: &Path, model: &Model) -> PathBuf {
    let directory = root.join(&model.name);
    fs::create_dir_all(&directory).unwrap();
    for (file, source) in &model.sources {
        fs::write(directory.join(file), source).unwrap();
    }
    directory
}

fn tools_available(test: &str) -> bool {
    !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
        && !support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test)
}

fn run_models(models: &[&Model]) -> (Vec<String>, Vec<(usize, Vec<String>)>) {
    static CALLS: AtomicUsize = AtomicUsize::new(0);
    let root = std::env::temp_dir().join(format!(
        "talia-fair-matrix-{}-{}",
        std::process::id(),
        CALLS.fetch_add(1, Ordering::Relaxed)
    ));
    let next = AtomicUsize::new(0);
    let lines = Mutex::new(vec![String::new(); models.len()]);
    let disagreements = Mutex::new(Vec::new());
    let workers = std::thread::available_parallelism().map_or(4, usize::from);
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some(model) = models.get(index) else {
                        break;
                    };
                    let directory = write_model(&root, model);
                    let tlc = run_engine(&directory, "tlc");
                    let native = run_engine(&directory, "native");
                    let z3 = run_engine(&directory, "symbolic");
                    let found = differences(model, &tlc, &native, &z3);
                    lines.lock().unwrap()[index] = format!(
                        "{} | tlc {:?} | native {:?} | z3 {:?} | {}",
                        model.name,
                        tlc.jobs,
                        native.jobs,
                        z3.jobs,
                        if found.is_empty() {
                            "agree".to_string()
                        } else {
                            found.join("; ")
                        }
                    );
                    if !found.is_empty() {
                        disagreements.lock().unwrap().push((index, found));
                    }
                    fs::remove_dir_all(&directory).unwrap();
                }
            });
        }
    });
    let _ = fs::remove_dir_all(&root);
    let mut disagreements = disagreements.into_inner().unwrap();
    disagreements.sort_by_key(|(index, _)| *index);
    (lines.into_inner().unwrap(), disagreements)
}

fn require_agreement(models: &[Model], test: &str) {
    if !tools_available(test) {
        return;
    }
    let only = std::env::var("TALIA_FAIR_MATRIX_ONLY").unwrap_or_default();
    let models = models
        .iter()
        .filter(|model| model.name.contains(&only))
        .collect::<Vec<_>>();
    let (lines, disagreements) = run_models(&models);
    if let Some(directory) = std::env::var_os("TALIA_FAIR_MATRIX_REPORT") {
        let path = Path::new(&directory).join(format!("{test}.txt"));
        fs::write(path, lines.join("\n") + "\n").unwrap();
    }
    let mut message = format!(
        "fair matrix: {} models, {} agree, {} disagree\n",
        models.len(),
        models.len() - disagreements.len(),
        disagreements.len()
    );
    for (index, found) in &disagreements {
        for line in found.iter().filter(|line| line.contains("definition")) {
            let _ = writeln!(
                message,
                "TLC against definition: {}: {line}",
                models[*index].name
            );
        }
    }
    for (index, found) in disagreements.iter().take(60) {
        let _ = writeln!(message, "{}: {}", models[*index].name, found.join("; "));
    }
    if let Some((index, _)) = disagreements.first() {
        for (file, source) in &models[*index].sources {
            let _ = writeln!(message, "--- {file}\n{source}");
        }
    }
    eprintln!("{message}");
    assert!(disagreements.is_empty(), "{message}");
}

pub(super) fn lean_verdict(name: &str) -> Option<&'static str> {
    include_str!("../../../fixtures/fair_matrix/lean_verdicts.txt")
        .lines()
        .find_map(|line| line.strip_prefix(name)?.strip_prefix(' '))
}

#[test]
fn the_lean_reference_gives_the_hand_verdict_on_the_listed_models() {
    let mut models = fault_models();
    models.extend(guard_regressions());
    models.extend(second_path_regressions());
    models.extend(implication_models());
    models.extend(
        all_cases()
            .iter()
            .filter(|case| case.is_fast())
            .map(model_of),
    );
    for model in &models {
        assert_eq!(
            lean_verdict(&model.name),
            Some(model.expected),
            "{}",
            model.name
        );
    }
}

#[test]
fn engines_give_the_defined_result_on_each_known_fairness_fault() {
    let mut models = fault_models();
    models.extend(guard_regressions());
    models.extend(second_path_regressions());
    models.extend(component_regressions());
    require_agreement(
        &models,
        "engines_give_the_defined_result_on_each_known_fairness_fault",
    );
}

fn model_of(case: &Case) -> Model {
    Model {
        name: case.name(),
        sources: case.sources(),
        expected: rule(case),
    }
}

#[test]
fn z3_answers_on_mapped_fairness_guards_that_compare_maps() {
    let models = all_cases()
        .iter()
        .filter(|case| Z3_UNKNOWN_BEFORE_KNOWN_KEYS.contains(&case.name().as_str()))
        .map(model_of)
        .collect::<Vec<_>>();
    assert_eq!(models.len(), Z3_UNKNOWN_BEFORE_KNOWN_KEYS.len());
    require_agreement(
        &models,
        "z3_answers_on_mapped_fairness_guards_that_compare_maps",
    );
}

#[test]
fn engines_agree_on_the_fast_subset_of_the_fairness_matrix() {
    let mut models = all_cases()
        .iter()
        .filter(|case| case.is_fast())
        .map(model_of)
        .collect::<Vec<_>>();
    assert_eq!(models.len(), 192);
    models.extend(implication_models());
    require_agreement(
        &models,
        "engines_agree_on_the_fast_subset_of_the_fairness_matrix",
    );
}

#[test]
#[ignore = "about an hour at 12 CPUs; the fast subset runs by default"]
fn engines_agree_on_each_model_of_the_fairness_matrix() {
    let mut models = all_cases().iter().map(model_of).collect::<Vec<_>>();
    assert_eq!(models.len(), 4800);
    models.extend(implication_models());
    require_agreement(
        &models,
        "engines_agree_on_each_model_of_the_fairness_matrix",
    );
}
