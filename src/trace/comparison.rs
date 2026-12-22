use super::*;

pub const DIFFERS_BY_TLC_VIEW_RULE: &str = "differs by TLC's rule under a view";

pub const NATIVE_FINDS_UNSAFE_VIEW: &str =
    "native finds that the view is not safe, which TLC does not test: view";

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ComparisonJob {
    pub property: String,
    pub scenario: String,
    pub spec: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
}

impl ComparisonJob {
    pub fn matches(&self, job: &JobReport) -> bool {
        self.property == job.property && self.scenario == job.scenario && self.spec == job.spec
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComparisonSummary {
    pub tlc_cannot_check_count: usize,
    pub tlc_cannot_check: Vec<ComparisonJob>,
    pub engines_disagree_count: usize,
    pub engines_disagree: Vec<ComparisonJob>,
    pub symbolic: Option<SymbolicComparison>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SymbolicComparison {
    pub definite_count: usize,
    pub inconclusive_count: usize,
    pub inconclusive: Vec<ComparisonJob>,
}

impl ComparisonSummary {
    pub(super) fn inconclusive(&self, job: &JobReport) -> bool {
        self.symbolic.as_ref().is_some_and(|symbolic| {
            symbolic
                .inconclusive
                .iter()
                .any(|candidate| candidate.matches(job))
        })
    }

    pub(super) fn inconclusive_row(&self, job: &JobReport) -> bool {
        self.inconclusive(job) && answers_its_expect(job)
    }
}

impl Serialize for ComparisonSummary {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        if let Some(symbolic) = &self.symbolic {
            return symbolic.serialize(serializer);
        }
        let mut summary = serializer.serialize_struct("ComparisonSummary", 4)?;
        summary.serialize_field("tlc_cannot_check_count", &self.tlc_cannot_check_count)?;
        summary.serialize_field("tlc_cannot_check", &self.tlc_cannot_check)?;
        summary.serialize_field("engines_disagree_count", &self.engines_disagree_count)?;
        summary.serialize_field("engines_disagree", &self.engines_disagree)?;
        summary.end()
    }
}

pub fn compare_tlc_native(tlc: &Report, native: &Report) -> (bool, ComparisonSummary) {
    let native_outside_tlc_range = native.warnings.iter().any(Warning::is_outside_tlc_range);
    let mut matched = tlc.jobs.len() == native.jobs.len();
    let mut tlc_cannot_check = Vec::new();
    let mut engines_disagree = Vec::new();
    for (tlc_job, native_job) in tlc.jobs.iter().zip(&native.jobs) {
        let integer_limit = tlc_integer_limit_failure(tlc_job);
        let refused = tlc_job.error.as_deref().is_some_and(|error| {
            error.starts_with(crate::backend::TLC_CANNOT_CHECK)
                || error.starts_with(super::tlc::TLC_CANNOT_CHECK_PROPERTY)
        });
        let cannot_check = (integer_limit && native_outside_tlc_range) || refused;
        if cannot_check {
            tlc_cannot_check.push(ComparisonJob {
                property: tlc_job.property.clone(),
                scenario: tlc_job.scenario.clone(),
                spec: tlc_job.spec.clone(),
                reason: None,
            });
        } else if !tlc_job.matched || tlc_job.actual != native_job.actual {
            matched = false;
        }
        if integer_limit && !native_outside_tlc_range {
            matched = false;
        }
        let tautology = tlc_job.reason.as_deref() == Some(TAUTOLOGY_REASON);
        let states_disagree = !cannot_check
            && !tautology
            && !native_job
                .symmetry
                .as_ref()
                .is_some_and(|symmetry| symmetry.annotated_quotient)
            && matches!(tlc_job.actual, Actual::Holds | Actual::Unreachable)
            && (tlc_job.states.is_none() || tlc_job.states != native_job.states);
        if states_disagree {
            matched = false;
        }
        let length = |trace: &Trace| trace.end.is_none().then_some(trace.steps.len());
        let traces_disagree = !cannot_check
            && tlc_job.kind != "temporal"
            && tlc_job.trace.as_ref().map(length) != native_job.trace.as_ref().map(length);
        if traces_disagree {
            matched = false;
        }
        if !cannot_check
            && (tlc_job.actual != native_job.actual || states_disagree || traces_disagree)
        {
            engines_disagree.push(ComparisonJob {
                property: tlc_job.property.clone(),
                scenario: tlc_job.scenario.clone(),
                spec: tlc_job.spec.clone(),
                reason: native_job.view.as_ref().and_then(|view| {
                    if view.state == ViewState::ProvedUnsafe {
                        Some(format!("{NATIVE_FINDS_UNSAFE_VIEW} {}", view.name))
                    } else {
                        view.tlc_rule
                            .as_ref()
                            .map(|rule| format!("{DIFFERS_BY_TLC_VIEW_RULE}: {rule}"))
                    }
                }),
            });
        }
        if !native_job.matched {
            matched = false;
        }
    }
    (
        matched,
        ComparisonSummary {
            tlc_cannot_check_count: tlc_cannot_check.len(),
            tlc_cannot_check,
            engines_disagree_count: engines_disagree.len(),
            engines_disagree,
            symbolic: None,
        },
    )
}

pub fn compare_symbolic_apalache(
    symbolic: &Report,
    apalache: &Report,
) -> (bool, ComparisonSummary) {
    let mut matched = symbolic.jobs.len() == apalache.jobs.len();
    let mut definite = 0;
    let mut inconclusive = Vec::new();
    for (left, right) in symbolic.jobs.iter().zip(&apalache.jobs) {
        if left.reason.as_deref() == Some("not selected") {
            continue;
        }
        if (&left.property, &left.scenario, &left.spec)
            != (&right.property, &right.scenario, &right.spec)
        {
            matched = false;
            continue;
        }
        if !answers_its_expect(left) || !answers_its_expect(right) {
            matched = false;
        }
        if left.actual == Actual::Timeout || right.actual == Actual::Timeout {
            inconclusive.push(ComparisonJob {
                property: left.property.clone(),
                scenario: left.scenario.clone(),
                spec: left.spec.clone(),
                reason: None,
            });
            continue;
        }
        if left.actual == Actual::NotChecked && right.actual == Actual::NotChecked {
            continue;
        }
        if right.actual == Actual::NotChecked && left.kind == "temporal" {
            continue;
        }
        if right.actual == Actual::Deadlock {
            continue;
        }
        definite += 1;
        if left.actual != right.actual {
            matched = false;
        }
        let trace_length = |job: &JobReport| job.trace.as_ref().map(|trace| trace.steps.len());
        if matches!(left.actual, Actual::Counterexample | Actual::Witness)
            && trace_length(left) != trace_length(right)
        {
            matched = false;
        }
    }
    if definite == 0 {
        matched = false;
    }
    (
        matched,
        ComparisonSummary {
            tlc_cannot_check_count: 0,
            tlc_cannot_check: vec![],
            engines_disagree_count: 0,
            engines_disagree: vec![],
            symbolic: Some(SymbolicComparison {
                definite_count: definite,
                inconclusive_count: inconclusive.len(),
                inconclusive,
            }),
        },
    )
}

fn answers_its_expect(job: &JobReport) -> bool {
    matches!(job.actual, Actual::Timeout | Actual::NotChecked) || job.matched || job.informative()
}

fn tlc_integer_limit_failure(job: &JobReport) -> bool {
    job.actual == Actual::ToolError
        && job.error.as_deref().is_some_and(|error| {
            error.contains("TLC can't handle a number this big")
                || error.contains("Overflow when computing")
                || error.contains("NumberFormatException")
                || error.contains("For input string")
        })
}
