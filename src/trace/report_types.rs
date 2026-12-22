use super::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Actual {
    Holds,
    InductiveHolds,
    NotInductive,
    BoundedHolds,
    Counterexample,
    Witness,
    Unreachable,
    BoundedUnreachable,
    Deadlock,
    Timeout,
    ToolError,
    NotChecked,
    NotRun,
    NotViolatedInSimulation,
}

impl Actual {
    pub fn name(&self) -> &'static str {
        match self {
            Self::Holds => "Holds",
            Self::InductiveHolds => "InductiveHolds",
            Self::NotInductive => "NotInductive",
            Self::BoundedHolds => "BoundedHolds",
            Self::Counterexample => "Counterexample",
            Self::Witness => "Witness",
            Self::Unreachable => "Unreachable",
            Self::BoundedUnreachable => "BoundedUnreachable",
            Self::Deadlock => "Deadlock",
            Self::Timeout => "Timeout",
            Self::ToolError => "ToolError",
            Self::NotChecked => "NotChecked",
            Self::NotRun => "NotRun",
            Self::NotViolatedInSimulation => "NotViolatedInSimulation",
        }
    }
}

impl Serialize for Actual {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        serializer.serialize_str(self.name())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum TransitionSiteKind {
    Choose,
    Action,
}

#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct TransitionSite {
    pub location: Span,
    pub kind: TransitionSiteKind,
    pub name: String,
    pub count: usize,
    pub percent: f64,
}

#[derive(Clone, Debug)]
pub struct JobReport {
    pub incomplete: Option<crate::budget::Incomplete>,
    pub property: String,
    pub index_name: Option<String>,
    pub index_results: Vec<JobReport>,
    pub kind: String,
    pub scenario: String,
    pub spec: String,
    pub step: bool,
    pub source: Span,
    pub expected: String,
    pub actual: Actual,
    pub matched: bool,
    pub states: Option<u64>,
    pub trace: Option<Trace>,
    pub error: Option<String>,
    pub reason: Option<String>,
    pub engine: String,
    pub bound: Option<usize>,
    pub transitions: Option<usize>,
    pub transitions_by_site: Vec<TransitionSite>,
    pub diagnosis: Option<Diagnosis>,
    pub depends_on: Vec<FairnessDependency>,
    pub dependency_note: Option<String>,
    pub symmetry: Option<SymmetryReport>,
    pub view: Option<super::view_gate::ViewMark>,
    pub replay: Option<super::ReplayMark>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SymmetryReport {
    pub group_size: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub orbits: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub not_applied: Option<String>,
    #[serde(skip)]
    pub annotated_quotient: bool,
}

pub(crate) fn symmetry_report(
    job: &Job,
    engine: &str,
    states: Option<u64>,
) -> Option<SymmetryReport> {
    let symmetry = job.symmetry.as_ref()?;
    let supported = matches!(engine, "native" | "tlc") && symmetry.applied;
    Some(SymmetryReport {
        group_size: symmetry.group_size,
        orbits: supported.then_some(states).flatten(),
        not_applied: (!supported).then(|| {
            if !symmetry.applied {
                symmetry
                    .not_applied
                    .as_deref()
                    .unwrap_or("not applied")
                    .strip_prefix("not applied: ")
                    .unwrap_or("temporal property")
                    .into()
            } else {
                "engine".into()
            }
        }),
        annotated_quotient: false,
    })
}

pub(crate) fn native_symmetry_report(
    job: &Job,
    states: Option<u64>,
    annotated_quotient: bool,
    not_applied: Option<&str>,
) -> Option<SymmetryReport> {
    let mut report = symmetry_report(job, "native", states)?;
    if annotated_quotient {
        report.orbits = states;
        report.not_applied = None;
        report.annotated_quotient = true;
    } else if let Some(reason) = not_applied {
        report.not_applied = Some(reason.into());
    }
    Some(report)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum WarningKind {
    LargePermutations,
    LargeDependentProduct,
    EnabledNotStep,
    EvaluationOrder,
    ClockNotRepeatable,
    Fairness,
    FingerprintCollision,
    InstanceConstraint,
    LazyValue,
    NonCanonicalMembership,
    NonCanonicalPrecedence,
    NonCanonicalPrime,
    NotCellStep,
    NotCheckedYet,
    OutsideTlcRange,
    RefinementConstraint,
    UnreachedStage,
    UnreadArgument,
    UnusedScenario,
    ViewHidesState,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Warning {
    pub kind: WarningKind,
    pub message: String,
    pub source: Span,
    pub value: Option<Value>,
    pub places: Vec<Span>,
    pub trace: Option<Box<Trace>>,
}

impl Serialize for Warning {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let status = self.status();
        let fingerprint = super::fingerprint_note::fingerprint_reference(self);
        let has_source = self.kind != WarningKind::ClockNotRepeatable;
        let fields = 2
            + usize::from(has_source)
            + usize::from(self.value.is_some() && fingerprint.is_none())
            + 7 * usize::from(fingerprint.is_some())
            + usize::from(!self.places.is_empty())
            + usize::from(self.trace.is_some())
            + usize::from(status.is_some());
        let mut warning = serializer.serialize_struct("Warning", fields)?;
        warning.serialize_field("kind", &self.kind)?;
        warning.serialize_field("message", &self.message)?;
        if has_source {
            warning.serialize_field("source", &self.source)?;
        }
        if let Some(reference) = fingerprint {
            warning.serialize_field("states", &reference.states)?;
            warning.serialize_field("max_state_bytes", &reference.max_state_bytes)?;
            warning.serialize_field("polyval_blocks", &reference.blocks())?;
            warning.serialize_field("fingerprint_algorithm", reference.algorithm())?;
            warning.serialize_field("reference_scope", super::fingerprint_note::REFERENCE_SCOPE)?;
            warning.serialize_field("reference_bound", &reference.bound())?;
            warning.serialize_field(
                "uncovered_risks",
                &reference.uncovered().collect::<Vec<_>>(),
            )?;
        } else if let Some(value) = &self.value {
            warning.serialize_field("value", value)?;
        }
        if !self.places.is_empty() {
            warning.serialize_field("places", &self.places)?;
        }
        if let Some(trace) = &self.trace {
            warning.serialize_field("trace", trace)?;
        }
        if let Some(status) = status {
            warning.serialize_field("status", status)?;
        }
        warning.end()
    }
}

impl Warning {
    pub fn is_outside_tlc_range(&self) -> bool {
        self.kind == WarningKind::OutsideTlcRange
    }

    pub fn shown_in_parity(&self) -> bool {
        self.is_outside_tlc_range()
            || matches!(
                self.kind,
                WarningKind::FingerprintCollision | WarningKind::ClockNotRepeatable
            )
    }

    pub fn status(&self) -> Option<&'static str> {
        (self.kind == WarningKind::InstanceConstraint).then(|| {
            if self.trace.is_some() {
                "broken"
            } else {
                "not_tested"
            }
        })
    }

    pub(crate) fn shown_message(&self, names: &crate::modules::NameTable) -> String {
        if self.trace.is_some() || self.kind == WarningKind::InstanceConstraint {
            self.message.clone()
        } else {
            names.translate_text(&self.message)
        }
    }
}

impl JobReport {
    pub(crate) fn deadlock_knowledge(&self) -> Option<&str> {
        if self.actual != Actual::Deadlock {
            return None;
        }
        let reason = self.reason.as_deref()?;
        let reason = reason
            .strip_prefix(SEARCH_STOPPED_REASON)
            .map_or(reason, |rest| rest.trim_start_matches(": "));
        [
            DEADLOCK_NO_FAILURE,
            DEADLOCK_NO_WITNESS,
            DEADLOCK_NOT_CHECKED,
            DEADLOCK_NOT_CHECKED_HOLDS,
            DEADLOCK_NOT_CHECKED_FAILS,
        ]
        .contains(&reason)
        .then_some(reason)
    }

    pub(crate) fn search_stopped(&self) -> bool {
        self.reason
            .as_deref()
            .is_some_and(|reason| reason.starts_with(SEARCH_STOPPED_REASON))
    }

    pub(super) fn bounded_miss(&self) -> bool {
        match self.actual {
            Actual::BoundedHolds => {
                self.expected == "Counterexample" || self.expected == "Deadlock"
            }
            Actual::BoundedUnreachable => self.expected == "Witness",
            _ => false,
        }
    }

    pub(super) fn no_deadlock_check(&self) -> bool {
        self.engine == "symbolic"
            && self.actual == Actual::BoundedHolds
            && self.expected == "Deadlock"
    }

    pub(super) fn informative(&self) -> bool {
        matches!(
            self.actual,
            Actual::BoundedHolds | Actual::BoundedUnreachable
        ) && !self.bounded_miss()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stopped {
    pub cause: String,
    pub fails: bool,
}

#[derive(Clone, Debug)]
pub struct Report {
    pub bound: Option<crate::bound::Bound>,
    pub graph: Option<crate::budget::Graph>,
    pub graph_omitted: Option<String>,
    pub graph_dir: Option<String>,
    pub jobs: Vec<JobReport>,
    pub warnings: Vec<Warning>,
    pub selection: Option<crate::plan::SelectionSummary>,
    pub comparison: Option<ComparisonSummary>,
    pub names: crate::modules::NameTable,
    pub clauses: Vec<String>,
    pub stopped: Option<Stopped>,
}
