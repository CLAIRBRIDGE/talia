use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReplayEnd {
    Invariant,
    StepInvariant,
    Assert,
    Structural,
    Reach,
    Deadlock,
    Temporal,
    Refinement,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ReplayMark {
    pub checked: bool,
    pub steps: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub fault: Option<String>,
    #[serde(skip)]
    pub end: ReplayEnd,
    #[serde(skip)]
    pub inductive: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub path: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub property: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub fairness: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub not_checked: Option<String>,
    #[serde(skip)]
    pub loop_step: Option<usize>,
}

impl ReplayMark {
    pub(super) fn line(&self, property: &str, names: &crate::modules::NameTable) -> String {
        if let Some(fault) = &self.fault {
            return format!("trace not replayed: {}", names.translate_text(fault));
        }
        let lasso = self.loop_step.is_some();
        if let Some(reason) = &self.not_checked {
            let kind = if lasso { "lasso" } else { "trace" };
            let path = if self.path == Some(true) {
                "path replayed; "
            } else {
                ""
            };
            return format!("{kind} {path}not checked: {}", names.translate_text(reason));
        }
        let steps = match self.steps {
            1 => "1 step is a step of the model".to_string(),
            steps => format!("the {} steps are steps of the model", grouped(steps as u64)),
        };
        let start = if self.inductive {
            format!("state 0 holds {property}, {steps}")
        } else if self.steps == 0 {
            "state 0 is an initial state".to_string()
        } else {
            format!("state 0 is an initial state, {steps}")
        };
        let last = if self.steps == 0 {
            "it"
        } else {
            "the last state"
        };
        let end = match self.end {
            ReplayEnd::Invariant => format!("{last} breaks {property}"),
            ReplayEnd::StepInvariant => format!("the last step breaks {property}"),
            ReplayEnd::Assert => format!("the last step fails the assert {property}"),
            ReplayEnd::Structural => format!("{last} is outside the declared types and ranges"),
            ReplayEnd::Reach => format!("{last} reaches {property}"),
            ReplayEnd::Deadlock => format!("{last} has no step"),
            ReplayEnd::Temporal => format!("the run breaks {property}"),
            ReplayEnd::Refinement => format!("the mapped run breaks {property}"),
        };
        if let Some(loop_step) = self.loop_step {
            return format!(
                "lasso replayed: {start}, the loop closes at step {loop_step}, each fairness condition holds on the loop, and {end}"
            );
        }
        format!("trace replayed: {start}, and {end}")
    }
}

pub fn replay_fault_error(actual: &Actual, engine: &str, mode: &str, fact: &str) -> String {
    format!(
        "Talia fault: the trace of this {} from engine {engine} ({mode}) does not replay on the model: {fact}. Talia does not give this result. Please report this fault of Talia, with the model.",
        actual.name()
    )
}

impl Report {
    pub(super) fn push_replay_line(&self, job: &JobReport, paint: Paint, out: &mut String) {
        if let Some(mark) = &job.replay {
            let line = mark.line(&self.job_name(job), &self.names);
            out.push_str(&format!("  {}\n", paint.dim(&line)));
        }
    }
}
