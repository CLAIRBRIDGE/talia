use crate::{
    cover::Features,
    generated::harness::Outcome,
    mask::{documented, mask},
    oracle::{Class, Finding, Job, RANGE_ERROR, jobs_of, without_index},
    run::EngineRun,
};

pub const NOT_AN_INVARIANT: &str = "--inductive requires the name of an invariant property";
pub const NOT_A_STATE_INVARIANT: &str = "--inductive is available only for state invariants";
const START_STATE_ERRORS: [&str; 2] = ["map lookup key is absent", RANGE_ERROR];
pub const PICKS: usize = 2;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Answer {
    Proved,
    NotInductive,
    FailsAtInit,
    NotAnInvariant,
    StartStateError,
    Other(String),
}

impl Answer {
    fn word(&self) -> &str {
        match self {
            Answer::Proved => "proved",
            Answer::NotInductive => "not inductive",
            Answer::FailsAtInit => "counterexample at init",
            Answer::NotAnInvariant => "not a state invariant",
            Answer::StartStateError => "run-time error in the start state",
            Answer::Other(_) => "no answer",
        }
    }

    fn decides(&self) -> bool {
        matches!(
            self,
            Answer::Proved | Answer::NotInductive | Answer::FailsAtInit
        )
    }
}

pub fn picks(native: &[Job]) -> Vec<&Job> {
    let named = |job: &&Job| job.property != "<structural>";
    let holds = native.iter().filter(named).find(|j| j.actual == "Holds");
    let fails = native
        .iter()
        .filter(named)
        .filter(|j| j.actual == "Counterexample")
        .min_by_key(|j| j.transitions.unwrap_or(usize::MAX));
    holds.into_iter().chain(fails).take(PICKS).collect()
}

pub fn name_of(job: &Job) -> String {
    without_index(&job.property)
}

pub fn answer(run: &EngineRun, name: &str) -> Answer {
    match &run.outcome {
        Outcome::Report(_, report) => {
            let jobs = jobs_of(report);
            let of_name: Vec<&Job> = jobs
                .iter()
                .filter(|j| without_index(&j.property) == name)
                .collect();
            let text = |job: &Job| {
                let text = if job.error.is_empty() {
                    &job.reason
                } else {
                    &job.error
                };
                text.lines().next().unwrap_or("").to_string()
            };
            let has = |actual: &str| of_name.iter().any(|j| j.actual == actual);
            if of_name.is_empty() {
                Answer::Other("the report has no job of that name".into())
            } else if has("Counterexample") {
                Answer::FailsAtInit
            } else if has("NotInductive") {
                Answer::NotInductive
            } else if of_name.iter().all(|j| j.actual == "InductiveHolds") {
                Answer::Proved
            } else {
                let job = of_name
                    .iter()
                    .find(|j| j.actual != "InductiveHolds")
                    .expect("one job is not a proof");
                let line = text(job);
                if line.contains(NOT_A_STATE_INVARIANT) {
                    Answer::NotAnInvariant
                } else if job.actual == "ToolError"
                    && START_STATE_ERRORS.iter().any(|e| line.contains(e))
                {
                    Answer::StartStateError
                } else {
                    Answer::Other(format!("{}: {line}", job.actual))
                }
            }
        }
        Outcome::Rejected(message) if message.contains(NOT_AN_INVARIANT) => Answer::NotAnInvariant,
        Outcome::Rejected(message) => {
            Answer::Other(format!("refused: {}", message.lines().next().unwrap_or("")))
        }
        Outcome::Hang => Answer::Other("stopped from outside, long after --timeout".into()),
        Outcome::Crash(signature) => Answer::Other(format!("crash: {signature}")),
    }
}

pub fn judge(
    native: &Job,
    runs: &[(&EngineRun, Answer)],
    names: &[String],
    features: &mut Features,
) -> Vec<Finding> {
    let mut out = Vec::new();
    let detail = |run: &EngineRun| format!("native: {native:?}\ncommand: {}", run.command);
    let fails = native.actual == "Counterexample";
    let fails_at_init = fails && native.transitions == Some(0);
    let no_trace = fails && native.transitions.is_none();
    for (run, answer) in runs {
        let label = format!("{} {}", run.binary, run.engine);
        features.add(
            "inductive answer",
            format!("{}: {}", run.engine, answer.word()),
        );
        if no_trace && matches!(answer, Answer::NotInductive | Answer::FailsAtInit) {
            out.push(Finding {
                class: Class::NotCompared,
                cause: format!(
                    "{}: native refutes the invariant with no trace, so init cannot be judged",
                    run.engine
                ),
                run: label,
                detail: detail(run),
            });
            continue;
        }
        let wrong = match answer {
            Answer::Proved if fails => Some("proved for an invariant that native refutes"),
            Answer::NotInductive if fails_at_init => {
                Some("not inductive for an invariant that native refutes at init")
            }
            Answer::FailsAtInit if !fails => {
                Some("a counterexample at init for an invariant that holds on native")
            }
            Answer::FailsAtInit if !fails_at_init => {
                Some("a counterexample at init where native's shortest trace has a step")
            }
            _ => None,
        };
        if let Some(cause) = wrong {
            out.push(Finding {
                class: Class::WrongAnswer,
                cause: format!("{}: {cause}", run.engine),
                run: label.clone(),
                detail: detail(run),
            });
        }
        if let Answer::Other(text) = answer {
            let cause = format!("{} {}", run.engine, mask(text, names));
            let class = if documented(&cause).is_some() {
                Class::Documented
            } else if text.starts_with("crash") {
                Class::Crash
            } else if text.starts_with("stopped from outside") {
                Class::TimeLimit
            } else if text.starts_with("ToolError") {
                Class::ToolError
            } else {
                Class::NoAnswer
            };
            out.push(Finding {
                class,
                cause,
                run: label,
                detail: detail(run),
            });
        }
    }
    let decided: Vec<&(&EngineRun, Answer)> = runs.iter().filter(|(_, a)| a.decides()).collect();
    if let [(first, one), (second, other)] = decided.as_slice()
        && one != other
    {
        out.push(Finding {
            class: Class::WrongAnswer,
            cause: format!(
                "induction: {} says {} and {} says {} for one invariant",
                first.engine,
                one.word(),
                second.engine,
                other.word()
            ),
            run: format!("{} {}", second.binary, second.engine),
            detail: format!("{}\ncommand: {}", detail(first), second.command),
        });
    }
    out
}
