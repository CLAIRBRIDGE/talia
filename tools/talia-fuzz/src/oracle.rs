use std::collections::BTreeMap;

use serde_json::Value;

use crate::{
    generated::harness::Outcome,
    mask::{documented, hidden_name, mask},
    run::EngineRun,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Class {
    WrongAnswer,
    Crash,
    Killed,
    OldNew,
    RefusedHiddenName,
    Refused,
    EngineGap,
    ToolError,
    Naming,
    Rewrite,
    Fmt,
    NotCompared,
    TimeLimit,
    BySeed,
    NoAnswer,
    Documented,
}

impl Class {
    pub fn label(self) -> &'static str {
        match self {
            Class::WrongAnswer => "WRONG ANSWER",
            Class::Crash => "crash",
            Class::Killed => "killed by the memory cap",
            Class::OldNew => "old and new differ",
            Class::RefusedHiddenName => "refused, names a hidden name",
            Class::Refused => "refused",
            Class::EngineGap => "engine gap",
            Class::ToolError => "tool error",
            Class::Naming => "report naming",
            Class::Rewrite => "a rewrite changes the result",
            Class::Fmt => "fmt is not idempotent",
            Class::NotCompared => "harness: not compared",
            Class::TimeLimit => "ignores the time limit",
            Class::BySeed => "by the seed",
            Class::NoAnswer => "no answer",
            Class::Documented => "documented limit",
        }
    }
    pub fn slug(self) -> &'static str {
        match self {
            Class::WrongAnswer => "wrong-answer",
            Class::Crash => "crash",
            Class::Killed => "killed",
            Class::OldNew => "old-new",
            Class::RefusedHiddenName => "refused-hidden-name",
            Class::Refused => "refused",
            Class::EngineGap => "engine-gap",
            Class::ToolError => "tool-error",
            Class::Naming => "naming",
            Class::Rewrite => "rewrite",
            Class::Fmt => "fmt",
            Class::NotCompared => "not-compared",
            Class::TimeLimit => "time-limit",
            Class::BySeed => "by-seed",
            Class::NoAnswer => "no-answer",
            Class::Documented => "documented",
        }
    }
    pub fn needs_rerun_alone(self, cause: &str) -> bool {
        self == Class::TimeLimit || self == Class::NoAnswer && cause.contains("Timeout")
    }
}

#[derive(Clone, Debug)]
pub struct Finding {
    pub class: Class,
    pub cause: String,
    pub run: String,
    pub detail: String,
}

#[derive(Clone, Debug)]
pub struct Job {
    pub property: String,
    pub scenario: String,
    pub spec: String,
    pub actual: String,
    pub error: String,
    pub reason: String,
    pub states: Option<u64>,
    pub transitions: Option<usize>,
}

pub fn jobs_of(report: &Value) -> Vec<Job> {
    let text = |job: &Value, key: &str| job[key].as_str().unwrap_or("").to_string();
    report["jobs"]
        .as_array()
        .map(|jobs| {
            jobs.iter()
                .map(|job| Job {
                    property: text(job, "property"),
                    scenario: text(job, "scenario"),
                    spec: text(job, "spec"),
                    actual: text(job, "actual"),
                    error: text(job, "error"),
                    reason: text(job, "reason"),
                    states: job["states"].as_u64(),
                    transitions: job["trace"]["steps"]
                        .as_array()
                        .map(|steps| steps.len().saturating_sub(1)),
                })
                .collect()
        })
        .unwrap_or_default()
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Verdict {
    Good,
    Bad,
    None,
}

fn verdict(actual: &str) -> Verdict {
    match actual {
        "Holds" | "BoundedHolds" | "Witness" => Verdict::Good,
        "Counterexample" | "Unreachable" | "BoundedUnreachable" => Verdict::Bad,
        _ => Verdict::None,
    }
}

pub fn without_index(property: &str) -> String {
    let mut out = String::new();
    let mut inside = false;
    for c in property.chars() {
        match c {
            '[' => inside = true,
            ']' => inside = false,
            _ if !inside => out.push(c),
            _ => {}
        }
    }
    out
}

pub const RANGE_ERROR: &str = "is outside its declared range";

pub fn range_error(jobs: &[Job]) -> bool {
    jobs.iter().any(|job| job.error.contains(RANGE_ERROR))
}

pub fn against_expected(run: &EngineRun, expected: bool) -> Option<Finding> {
    let Outcome::Report(_, report) = &run.outcome else {
        return None;
    };
    let jobs = jobs_of(report);
    let finding = |cause: String| Finding {
        class: Class::WrongAnswer,
        cause: format!("{}: {cause}", run.engine),
        run: format!("{} {}", run.binary, run.engine),
        detail: format!("{jobs:?}"),
    };
    let named: Vec<&str> = jobs
        .iter()
        .filter_map(|job| {
            job.error
                .split(RANGE_ERROR)
                .next()
                .filter(|_| job.error.contains(RANGE_ERROR))
        })
        .filter_map(|before| before.split_whitespace().last())
        .collect();
    if let Some(own) = named
        .iter()
        .find(|name| !(**name == "v" || name.ends_with(".v")))
    {
        return Some(finding(format!(
            "the range error names {own}, a state of the model, and not the state of the module"
        )));
    }
    let word = |error: bool| {
        if error {
            "a range error"
        } else {
            "no range error"
        }
    };
    let got = !named.is_empty();
    (got != expected).then(|| {
        finding(format!(
            "{} with refines where the model was built to give {}",
            word(got),
            word(expected)
        ))
    })
}

fn first_line(text: &str) -> &str {
    text.lines().find(|l| !l.trim().is_empty()).unwrap_or("")
}

pub fn front_end(run: &EngineRun, names: &[String], files: &[(String, String)]) -> Option<Finding> {
    let (class, cause, detail) = match &run.outcome {
        Outcome::Report(..) => return None,
        Outcome::Rejected(message) => {
            let cause = mask(message, names);
            let class = if documented(&cause).is_some() {
                Class::Documented
            } else if hidden_name(message, files).is_some() {
                Class::RefusedHiddenName
            } else {
                Class::Refused
            };
            (class, cause, message.clone())
        }
        other => return Some(broken_run(run, other, names)),
    };
    Some(Finding {
        class,
        cause,
        run: format!("{} {}", run.binary, run.engine),
        detail,
    })
}

fn broken_run(run: &EngineRun, outcome: &Outcome, names: &[String]) -> Finding {
    let (class, cause) = match outcome {
        Outcome::Hang => (
            Class::TimeLimit,
            format!(
                "{}: the run is stopped from outside, long after --timeout",
                run.engine
            ),
        ),
        Outcome::Crash(_) if run.killed => (
            Class::Killed,
            format!(
                "{}: killed by a signal under the cgroup cap with --memory-limit set",
                run.engine
            ),
        ),
        Outcome::Crash(_) if run.stderr.contains("stopped at its memory limit") => (
            Class::NoAnswer,
            format!("{}: the run stopped at its memory limit", run.engine),
        ),
        Outcome::Crash(signature) => (
            Class::Crash,
            format!("{}: {}", run.engine, mask(signature, names)),
        ),
        Outcome::Rejected(message) => {
            let cause = format!(
                "{} refuses a model that native accepts: {}",
                run.engine,
                mask(message, names)
            );
            let class = if documented(&cause).is_some() {
                Class::Documented
            } else {
                Class::EngineGap
            };
            (class, cause)
        }
        Outcome::Report(..) => unreachable!("a report is not a broken run"),
    };
    Finding {
        class,
        cause,
        run: format!("{} {}", run.binary, run.engine),
        detail: run.stderr.chars().take(2000).collect(),
    }
}

type Key = (String, String, String);

fn by_shown_name(jobs: &[Job]) -> BTreeMap<Key, Vec<&Job>> {
    let mut map: BTreeMap<Key, Vec<&Job>> = BTreeMap::new();
    for job in jobs {
        let key = (
            without_index(&job.property),
            job.scenario.clone(),
            job.spec.clone(),
        );
        map.entry(key).or_default().push(job);
    }
    map
}

fn group_verdict(jobs: &[&Job]) -> (Verdict, Option<usize>) {
    let bad: Vec<&&Job> = jobs
        .iter()
        .filter(|j| verdict(&j.actual) == Verdict::Bad)
        .collect();
    if !bad.is_empty() {
        return (Verdict::Bad, bad.iter().filter_map(|j| j.transitions).min());
    }
    if jobs.iter().any(|j| verdict(&j.actual) == Verdict::None) {
        return (Verdict::None, None);
    }
    (
        Verdict::Good,
        jobs.iter().filter_map(|j| j.transitions).min(),
    )
}

pub fn against_native(
    native: &[Job],
    run: &EngineRun,
    length: usize,
    names: &[String],
) -> Vec<Finding> {
    let report = match &run.outcome {
        Outcome::Report(_, report) => report,
        other => return vec![broken_run(run, other, names)],
    };
    let label = format!("{} {}", run.binary, run.engine);
    let engine = &run.engine;
    let jobs = jobs_of(report);
    let theirs = by_shown_name(&jobs);
    let mut out = Vec::new();
    let mut push = |class, cause: String, detail: String| {
        out.push(Finding {
            class,
            cause,
            run: label.clone(),
            detail,
        })
    };
    let (native_error, their_error) = (range_error(native), range_error(&jobs));
    if native_error != their_error {
        let word = |error: bool| {
            if error {
                "a range error"
            } else {
                "no range error"
            }
        };
        push(
            Class::WrongAnswer,
            format!(
                "{engine} reports {} where native reports {}",
                word(their_error),
                word(native_error)
            ),
            format!("native: {native:?}\n{engine}: {jobs:?}"),
        );
    }
    for (key, ours) in by_shown_name(native) {
        let (native_verdict, native_trace) = group_verdict(&ours);
        let detail = |their: &[&Job]| format!("native: {ours:?}\n{engine}: {their:?}");
        let Some(their) = theirs.get(&key) else {
            push(
                Class::EngineGap,
                format!("{engine} has no job for a job of native"),
                format!("native: {ours:?}"),
            );
            continue;
        };
        let silent =
            |j: &&&Job| verdict(&j.actual) == Verdict::None && !j.error.contains(RANGE_ERROR);
        for job in their.iter().filter(silent) {
            let text = if job.error.is_empty() {
                &job.reason
            } else {
                &job.error
            };
            let class = match job.actual.as_str() {
                "ToolError" if !text.contains("unknown") && !text.contains("not supported") => {
                    Class::ToolError
                }
                _ => Class::NoAnswer,
            };
            let cause = format!("{engine} {}: {}", job.actual, mask(first_line(text), names));
            let class = if documented(&cause).is_some() {
                Class::Documented
            } else {
                class
            };
            push(class, cause, detail(their));
        }
        let (their_verdict, _) = group_verdict(their);
        let failing = |jobs: &[&Job], indexed: bool| {
            jobs.iter()
                .any(|j| verdict(&j.actual) == Verdict::Bad && j.property.contains('[') == indexed)
        };
        if failing(&ours, true) && failing(their, false) && !failing(their, true) {
            push(
                Class::Naming,
                format!("{engine} names a failing job of an indexed instance without its index"),
                detail(their),
            );
        }
        if native_verdict == Verdict::None || their_verdict == Verdict::None {
            continue;
        }
        if native_verdict == their_verdict {
            continue;
        }
        let bounded = their.iter().any(|j| j.actual.starts_with("Bounded"));
        if bounded && native_trace.is_some_and(|t| t > length) {
            continue;
        }
        if bounded && native_trace.is_none() {
            push(
                Class::NotCompared,
                format!(
                    "{engine} is bounded and the native job has no trace, so the bound cannot be judged"
                ),
                detail(their),
            );
            continue;
        }
        let actual = |jobs: &[&Job]| {
            let mut all: Vec<&str> = jobs.iter().map(|j| j.actual.as_str()).collect();
            all.sort();
            all.dedup();
            all.join("/")
        };
        push(
            Class::WrongAnswer,
            format!(
                "{engine} says {} where native says {}",
                actual(their),
                actual(&ours)
            ),
            detail(their),
        );
    }
    out
}

pub fn old_against_new(old: &EngineRun, new: &EngineRun, names: &[String]) -> Vec<Finding> {
    let finding = |cause: String, detail: String| Finding {
        class: Class::OldNew,
        cause,
        run: "old native, new native".into(),
        detail,
    };
    let (old_jobs, new_jobs) = match (&old.outcome, &new.outcome) {
        (Outcome::Report(_, a), Outcome::Report(_, b)) => (jobs_of(a), jobs_of(b)),
        (a, b) => {
            let kind = |o: &Outcome| match o {
                Outcome::Report(..) => "accepts".to_string(),
                Outcome::Rejected(m) => format!("refuses ({})", mask(m, names)),
                Outcome::Crash(s) if s.contains("memory limit") => {
                    "stops at its memory limit".to_string()
                }
                Outcome::Crash(s) => format!("crashes ({})", mask(s, names)),
                Outcome::Hang => "runs past the outer limit".to_string(),
            };
            let (a, b) = (kind(a), kind(b));
            if a == b {
                return vec![];
            }
            return vec![finding(format!("old {a}, new {b}"), String::new())];
        }
    };
    let mut out = Vec::new();
    for new_job in &new_jobs {
        let same = |j: &&Job| {
            j.property == new_job.property
                && j.scenario == new_job.scenario
                && j.spec == new_job.spec
        };
        let Some(old_job) = old_jobs.iter().find(same) else {
            out.push(finding(
                "new has a job that old does not have".into(),
                format!("new: {new_job:?}"),
            ));
            continue;
        };
        let detail = format!("old: {old_job:?}\nnew: {new_job:?}");
        let (a, b) = (verdict(&old_job.actual), verdict(&new_job.actual));
        if a == Verdict::None || b == Verdict::None {
            continue;
        }
        if old_job.actual != new_job.actual {
            let cause = format!(
                "native verdict changes: old {}, new {}",
                old_job.actual, new_job.actual
            );
            out.push(finding(cause, detail));
        } else if old_job.states != new_job.states {
            out.push(finding("native state count changes".into(), detail));
        }
    }
    if old_jobs.len() > new_jobs.len() {
        out.push(finding(
            "old has a job that new does not have".into(),
            String::new(),
        ));
    }
    out
}
