use super::*;

#[derive(Serialize)]
pub(super) struct JobReportWire<'a> {
    #[serde(skip_serializing_if = "Option::is_none")]
    incomplete: &'a Option<crate::budget::Incomplete>,
    property: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    kind: Option<&'a str>,
    scenario: &'a str,
    spec: &'a str,
    #[serde(skip_serializing_if = "Option::is_none")]
    step: Option<bool>,
    source: &'a Span,
    expected: &'a str,
    actual: &'a Actual,
    matched: Option<bool>,
    trace: Option<TraceWire<'a>>,
    error: &'a Option<String>,
    reason: &'a Option<String>,
    engine: &'a str,
    bound: Option<usize>,
    states: Option<u64>,
    transitions: Option<usize>,
    transitions_by_site: &'a [TransitionSite],
    diagnosis: &'a Option<Diagnosis>,
    depends_on: &'a [FairnessDependency],
    #[serde(skip_serializing_if = "Option::is_none")]
    dependency_note: &'a Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    symmetry: &'a Option<SymmetryReport>,
    #[serde(skip_serializing_if = "Option::is_none")]
    view: &'a Option<super::view_gate::ViewMark>,
    #[serde(skip_serializing_if = "Option::is_none")]
    replay: &'a Option<super::ReplayMark>,
    #[serde(skip_serializing_if = "IndexResults::is_empty")]
    pub(super) index_results: IndexResults<'a>,
}

pub(super) enum IndexResults<'a> {
    Internal(&'a [JobReport]),
    Displayed(&'a [DisplayedJob]),
}

impl IndexResults<'_> {
    fn is_empty(&self) -> bool {
        match self {
            Self::Internal(jobs) => jobs.is_empty(),
            Self::Displayed(jobs) => jobs.is_empty(),
        }
    }
}

impl Serialize for IndexResults<'_> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Internal(jobs) => jobs.serialize(serializer),
            Self::Displayed(jobs) => jobs.serialize(serializer),
        }
    }
}

impl<'a> From<&'a JobReport> for JobReportWire<'a> {
    fn from(report: &'a JobReport) -> Self {
        Self::with_forms(report, None)
    }
}

impl<'a> JobReportWire<'a> {
    pub(super) fn with_forms(report: &'a JobReport, forms: Option<&'a [StepForm]>) -> Self {
        Self {
            incomplete: &report.incomplete,
            property: &report.property,
            kind: (report.kind == "assert").then_some(report.kind.as_str()),
            scenario: &report.scenario,
            spec: &report.spec,
            step: report.step.then_some(true),
            source: &report.source,
            expected: &report.expected,
            actual: &report.actual,
            matched: (!report.informative()
                && report.incomplete.is_none()
                && report.actual != Actual::NotRun)
                .then_some(report.matched),
            trace: report
                .trace
                .as_ref()
                .map(|trace| TraceWire { trace, forms }),
            error: &report.error,
            reason: &report.reason,
            engine: &report.engine,
            bound: report.bound,
            states: report.states,
            transitions: report.transitions,
            transitions_by_site: &report.transitions_by_site,
            diagnosis: &report.diagnosis,
            depends_on: &report.depends_on,
            dependency_note: &report.dependency_note,
            symmetry: &report.symmetry,
            view: &report.view,
            replay: &report.replay,
            index_results: IndexResults::Internal(&report.index_results),
        }
    }
}

pub(super) fn display_job(mut job: JobReport, names: &crate::modules::NameTable) -> DisplayedJob {
    if names.is_mapped_assert_job(&job.property) {
        job.kind = "assert".into();
    }
    let shown = job
        .index_name
        .take()
        .unwrap_or_else(|| job.property.clone());
    job.property = names.display(&shown).into();
    job.scenario = names.display(&job.scenario).into();
    job.spec = names.display(&job.spec).into();
    if job.reason.as_deref() != Some(MEMORY_STOP_REASON) {
        if let Some(error) = &mut job.error {
            *error = names.translate_text(error);
        }
        if let Some(reason) = &mut job.reason {
            *reason = names.translate_text(reason);
        }
    }
    if let Some(note) = &mut job.dependency_note {
        *note = names.translate_text(note);
    }
    if let Some(fault) = job.replay.as_mut().and_then(|mark| mark.fault.as_mut()) {
        *fault = names.translate_text(fault);
    }
    for site in &mut job.transitions_by_site {
        site.name = names.display(&site.name).into();
    }
    let forms = job
        .trace
        .as_mut()
        .map(|trace| {
            trace
                .steps
                .iter_mut()
                .map(|step| translate_step(step, names))
                .collect()
        })
        .unwrap_or_default();
    if let Some(diagnosis) = &mut job.diagnosis {
        diagnosis.kind = names.translate_text(&diagnosis.kind);
        for action in &mut diagnosis.actions {
            action.name = names.display(&action.name).into();
            action.enabled_pattern = names.translate_text(&action.enabled_pattern);
        }
    }
    for dependency in &mut job.depends_on {
        dependency.text = names.translate_text(&dependency.text);
    }
    if let Some(view) = &mut job.view
        && let Some(witness) = &mut view.witness
    {
        witness.kept = names.translate_text(&witness.kept);
        witness.dropped = names.translate_text(&witness.dropped);
        witness.reached_by = names.translate_text(&witness.reached_by);
    }
    let index_results = std::mem::take(&mut job.index_results)
        .into_iter()
        .map(|part| display_job(part, names))
        .collect();
    DisplayedJob {
        job,
        forms,
        index_results,
    }
}

fn display_comparison(comparison: &mut ComparisonSummary, names: &crate::modules::NameTable) {
    let translate = |job: &mut ComparisonJob| {
        job.property = names.display(&job.property).into();
        job.scenario = names.display(&job.scenario).into();
        job.spec = names.display(&job.spec).into();
    };
    for job in &mut comparison.tlc_cannot_check {
        translate(job);
    }
    for job in &mut comparison.engines_disagree {
        translate(job);
    }
    if let Some(symbolic) = &mut comparison.symbolic {
        for job in &mut symbolic.inconclusive {
            translate(job);
        }
    }
}

impl Serialize for JobReport {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        JobReportWire::from(self).serialize(serializer)
    }
}

impl Serialize for Report {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        let fields = 3
            + usize::from(self.bound.is_some())
            + usize::from(self.graph.is_some())
            + usize::from(self.graph_omitted.is_some())
            + usize::from(self.graph_dir.is_some())
            + usize::from(self.selection.is_some())
            + usize::from(self.stopped.is_some())
            + usize::from(self.comparison.is_some())
            + usize::from(!self.clauses.is_empty());
        let mut report = serializer.serialize_struct("Report", fields)?;
        report.serialize_field("format", "talia-check-v1")?;
        if let Some(bound) = &self.bound {
            report.serialize_field("bound", bound)?;
        }
        if let Some(graph) = &self.graph {
            report.serialize_field("graph", graph)?;
        }
        if let Some(reason) = &self.graph_omitted {
            report.serialize_field("graph_omitted", reason)?;
        }
        if let Some(dir) = &self.graph_dir {
            report.serialize_field("graph_dir", dir)?;
        }
        if let Some(selection) = &self.selection {
            report.serialize_field("selection", selection)?;
        }
        if let Some(stopped) = &self.stopped {
            report.serialize_field("stopped", &stopped.cause)?;
        }
        struct DisplayedJobs<'a>(&'a Report);
        impl Serialize for DisplayedJobs<'_> {
            fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                use serde::ser::SerializeSeq;
                let mut sequence = serializer.serialize_seq(Some(self.0.jobs.len()))?;
                for job in &self.0.jobs {
                    sequence.serialize_element(&display_job(job.clone(), &self.0.names))?;
                }
                sequence.end()
            }
        }
        report.serialize_field("jobs", &DisplayedJobs(self))?;
        let warnings = self
            .warnings
            .iter()
            .cloned()
            .map(|mut warning| {
                warning.message = warning.shown_message(&self.names);
                if let Some(value) = &mut warning.value {
                    translate_value(value, &self.names);
                }
                if let Some(trace) = &mut warning.trace {
                    for step in &mut trace.steps {
                        translate_step(step, &self.names);
                    }
                }
                warning
            })
            .collect::<Vec<_>>();
        report.serialize_field("warnings", &warnings)?;
        if !self.clauses.is_empty() {
            report.serialize_field("clauses", &self.clauses)?;
        }
        if let Some(comparison) = &self.comparison {
            let mut comparison = comparison.clone();
            display_comparison(&mut comparison, &self.names);
            report.serialize_field("comparison", &comparison)?;
        }
        report.end()
    }
}

impl Report {
    #[cfg(feature = "native")]
    pub(crate) fn displayed_jobs(&self) -> Vec<DisplayedJob> {
        self.jobs
            .iter()
            .cloned()
            .map(|job| display_job(job, &self.names))
            .collect()
    }

    #[cfg(feature = "native")]
    pub(crate) fn displayed_warnings(&self) -> Vec<Warning> {
        self.warnings
            .iter()
            .cloned()
            .map(|mut warning| {
                warning.message = warning.shown_message(&self.names);
                if let Some(value) = &mut warning.value {
                    translate_value(value, &self.names);
                }
                if let Some(trace) = &mut warning.trace {
                    for step in &mut trace.steps {
                        translate_step(step, &self.names);
                    }
                }
                warning
            })
            .collect()
    }

    pub fn matched(&self) -> bool {
        !self.stopped.as_ref().is_some_and(|stopped| stopped.fails)
            && self.jobs.iter().all(|job| {
                job.reason.as_deref() == Some("not selected")
                    || job.matched
                    || job.informative()
                    || (job.engine == "tlc"
                        && self.comparison.as_ref().is_some_and(|comparison| {
                            comparison
                                .tlc_cannot_check
                                .iter()
                                .any(|candidate| candidate.matches(job))
                        }))
            })
    }

    pub fn was_interrupted(&self) -> bool {
        self.jobs
            .iter()
            .any(|job| job.reason.as_deref() == Some("interrupted"))
    }

    pub fn include_selection(
        &mut self,
        selection: crate::plan::SelectionSummary,
        unselected: &[Job],
        engines: &[&str],
    ) {
        for engine in engines {
            self.jobs
                .extend(unselected.iter().map(|job| not_selected(job, engine)));
        }
        self.join_indexed_reaches(&|_| None);
        self.selection = Some(selection);
    }

    pub fn json(&self) -> String {
        let mut text = serde_json::to_string(self).expect("reports are JSON serializable");
        text.push('\n');
        text
    }
}
