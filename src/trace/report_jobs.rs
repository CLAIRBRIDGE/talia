use super::*;

pub(super) fn not_selected(job: &Job, engine: &str) -> JobReport {
    JobReport {
        property: job.property.clone(),
        kind: job.kind.clone(),
        scenario: job.scenario.clone(),
        spec: job.spec.clone(),
        step: job.step,
        source: job.span.clone(),
        expected: expectation_name(&job.expected).into(),
        actual: Actual::NotChecked,
        matched: false,
        trace: None,
        error: None,
        reason: Some("not selected".into()),
        engine: engine.into(),
        bound: None,
        states: None,
        transitions: None,
        transitions_by_site: vec![],
        diagnosis: None,
        depends_on: vec![],
        incomplete: None,
        dependency_note: None,
        symmetry: symmetry_report(job, engine, None),
        view: None,
        index_name: None,
        index_results: vec![],
        replay: None,
    }
}

pub(super) fn unavailable_job(
    job: &Job,
    engine: &str,
    bound: Option<usize>,
    error: &str,
) -> JobReport {
    JobReport {
        property: job.property.clone(),
        kind: job.kind.clone(),
        scenario: job.scenario.clone(),
        spec: job.spec.clone(),
        step: job.step,
        source: job.span.clone(),
        expected: expectation_name(&job.expected).into(),
        actual: Actual::ToolError,
        matched: false,
        trace: None,
        error: Some(error.into()),
        reason: None,
        engine: engine.into(),
        bound,
        states: None,
        transitions: None,
        transitions_by_site: vec![],
        diagnosis: None,
        depends_on: vec![],
        incomplete: None,
        dependency_note: None,
        symmetry: symmetry_report(job, engine, None),
        view: None,
        index_name: None,
        index_results: vec![],
        replay: None,
    }
}

pub(super) fn unavailable_report(
    jobs: &[Job],
    model: &Checked,
    engine: &str,
    bound: Option<usize>,
    error: &str,
) -> Report {
    let mut report = Report {
        stopped: None,
        jobs: jobs
            .iter()
            .map(|job| unavailable_job(job, engine, bound, error))
            .collect(),
        warnings: fairness_warnings(model),
        bound: None,
        graph: None,
        graph_omitted: None,
        graph_dir: None,
        selection: None,
        comparison: None,
        names: model.names.clone(),
        clauses: vec![],
    };
    report.join_indexed_reaches(&|_| None);
    report
}

pub(super) fn tlc_clause_lines(jobs: &[Job], model: &Checked) -> Vec<String> {
    jobs.iter()
        .flat_map(|job| job.constraints.iter().cloned())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|constraint| {
            format!(
                "constraint {}: applied (TLC does not count the states it stops)",
                model.names.display(&constraint)
            )
        })
        .collect()
}

pub(super) fn bounded_clause_lines(jobs: &[Job], model: &Checked) -> Vec<String> {
    jobs.iter()
        .filter_map(|job| job.view.clone())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .map(|view| {
            format!(
                "view {}: not applied (bounded search does not merge states)",
                model.names.display(&view)
            )
        })
        .collect()
}

pub fn interrupted_jobs(jobs: &[Job], engine: &str, bound: Option<usize>) -> Vec<JobReport> {
    jobs.iter()
        .map(|job| JobReport {
            property: job.property.clone(),
            kind: job.kind.clone(),
            scenario: job.scenario.clone(),
            spec: job.spec.clone(),
            step: job.step,
            source: job.span.clone(),
            expected: expectation_name(&job.expected).into(),
            actual: Actual::NotChecked,
            matched: false,
            trace: None,
            error: Some("not checked because talia check was interrupted".into()),
            reason: Some("interrupted".into()),
            engine: engine.into(),
            bound,
            states: None,
            transitions: None,
            transitions_by_site: vec![],
            diagnosis: None,
            depends_on: vec![],
            incomplete: None,
            dependency_note: None,
            symmetry: symmetry_report(job, engine, None),
            view: None,
            index_name: None,
            index_results: vec![],
            replay: None,
        })
        .collect()
}

pub fn apalache_text_stop_report(
    jobs: &[Job],
    model: &Checked,
    bound: usize,
    interrupted: bool,
    message: &str,
) -> Report {
    let mut report = unavailable_report(jobs, model, "apalache", Some(bound), message);
    if interrupted {
        report.jobs = interrupted_jobs(jobs, "apalache", Some(bound));
        return report;
    }
    for job in &mut report.jobs {
        if matches!(job.kind.as_str(), "temporal" | "refinement_fairness") {
            job.actual = Actual::NotChecked;
            job.error = Some("temporal properties are not checked by the Apalache engine".into());
        } else {
            job.actual = Actual::Timeout;
        }
    }
    report
}
