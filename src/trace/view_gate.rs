use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ViewState {
    ProvedSafe,
    ProvedUnsafe,
    Unknown,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ViewWitness {
    pub observation: String,
    pub kept: String,
    pub dropped: String,
    pub reached_by: String,
    pub kept_value: String,
    pub dropped_value: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ViewMark {
    pub name: String,
    pub state: ViewState,
    pub applied: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub conditional: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub witness: Option<ViewWitness>,
    pub accepted: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tlc_rule: Option<String>,
    #[serde(skip)]
    pub verdict_matched: bool,
}

pub const TLC_LIVENESS_UNDER_VIEW: &str = "TLC keeps one liveness edge for each view value, so a TLC liveness result under a view can depend on the order of the actions";

fn liveness_job(job: &JobReport) -> bool {
    matches!(job.kind.as_str(), "temporal" | "refinement_fairness")
}

fn place(span: &Span) -> String {
    format!("{}:{}", short_file(&span.file), span.line)
}

pub fn apply_view_gate(
    report: &mut Report,
    checked: &Checked,
    accept_unverified: bool,
    simulation: bool,
) -> bool {
    let mut passed = super::fairness_note::undecided_inexact_fairness(report, checked);
    let mut views = BTreeMap::new();
    let mut lines = BTreeSet::new();
    for job in &mut report.jobs {
        if job.reason.as_deref() == Some("not selected") {
            continue;
        }
        let Some(view) = views
            .entry(job.spec.clone())
            .or_insert_with(|| crate::check::spec_view_safety(checked, &job.spec))
            .as_ref()
        else {
            continue;
        };
        let name = checked.names.display(&view.view).to_string();
        let spec = checked.names.display(&job.spec).to_string();
        if let Some(mark) = &job.view
            && mark.state == ViewState::ProvedUnsafe
        {
            passed = false;
            lines.insert(format!(
                "view {name} (spec {spec}): not safe; the checks of this spec report the witness"
            ));
            continue;
        }
        let applied = match job.engine.as_str() {
            "native" => !simulation && job.actual != Actual::NotViolatedInSimulation,
            "tlc" => true,
            _ => false,
        };
        let reason = view.first_reason().map(|reason| {
            format!(
                "view {name} is not proved safe: {} ({})",
                checked.names.translate_text(&reason.text),
                place(&reason.span)
            )
        });
        let state = if view.proved_safe() {
            ViewState::ProvedSafe
        } else {
            ViewState::Unknown
        };
        let conditional = if !applied {
            None
        } else if state == ViewState::Unknown {
            Some(format!("conditional on an unverified view {name}"))
        } else if job.engine == "tlc" && liveness_job(job) {
            Some(format!("conditional: TLC liveness under view {name}"))
        } else {
            None
        };
        if applied {
            lines.insert(match &reason {
                Some(reason) => {
                    format!("{reason}; the results of spec {spec} under it are conditional")
                }
                None => format!("view {name} (spec {spec}): proved safe"),
            });
        }
        if conditional.is_some() && state == ViewState::ProvedSafe {
            lines.insert(format!(
                "view {name} (spec {spec}): {TLC_LIVENESS_UNDER_VIEW}; TLC liveness results are conditional"
            ));
        }
        if applied && job.engine == "tlc" && job.diagnosis.is_some() {
            job.diagnosis = Some(Diagnosis {
                kind: format!("view_loop:{}", view.view),
                actions: vec![],
                loop_actions: vec![],
            });
        }
        let verdict_matched = job.matched;
        let tlc_rule = job.view.take().and_then(|mark| mark.tlc_rule);
        if conditional.is_some() && !accept_unverified && job.matched {
            job.matched = false;
            passed = false;
        }
        job.view = Some(ViewMark {
            name,
            state,
            applied,
            conditional,
            reason,
            witness: None,
            accepted: accept_unverified,
            verdict_matched,
            tlc_rule,
        });
    }
    for line in lines {
        if !report.clauses.contains(&line) {
            report.clauses.push(line);
        }
    }
    passed
}

pub(super) fn conditional_line(
    job: &JobReport,
    mark: &ViewMark,
    name: &str,
    actual: &str,
    paint: Paint,
) -> Option<String> {
    let conditional = mark.conditional.as_ref()?;
    let sign = if mark.accepted && mark.verdict_matched {
        paint.info("•")
    } else {
        paint.fail("✗")
    };
    Some(if mark.verdict_matched {
        format!("{sign} {name}: {actual}, {conditional}")
    } else {
        format!(
            "{sign} {name}: expected {}, got {}, {conditional}",
            job.expected,
            paint.red(actual)
        )
    })
}

pub fn unsafe_view_error(name: &str, spec: &str, witness: &ViewWitness) -> String {
    format!(
        "view {name} is not safe for spec {spec}: two reachable states with the same view value differ in {}\n  kept:    {} ({} = {})\n  dropped: {}, reached by {} ({} = {})\nThe search keeps one state for each view value, so the results of spec {spec} would be those of the state that it keeps.",
        witness.observation,
        witness.kept,
        witness.observation,
        witness.kept_value,
        witness.dropped,
        witness.reached_by,
        witness.observation,
        witness.dropped_value,
    )
}
