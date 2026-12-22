use super::result_order::{complete_match, mark_stop};
use super::*;

#[allow(clippy::too_many_arguments)]
pub(in crate::explore) fn report_job<'a>(
    explorer: &Explorer<'a>,
    checked: &Checked,
    job: &Job,
    graph: &Graph<'a>,
    assumption_check: bool,
    annotated_temporal: bool,
    symmetry_not_applied: Option<&str>,
    parity: bool,
    budget: Option<&crate::budget::Incomplete>,
) -> JobReport {
    if search_setup::always_stop::stopped(graph, budget)
        && let Some(safety) = search_setup::always_stop::safety_job(graph, job)
    {
        let mut report = super::report_original(
            explorer,
            checked,
            &safety,
            graph,
            assumption_check,
            annotated_temporal,
            symmetry_not_applied,
            parity,
            budget,
        );
        report.kind = job.kind.clone();
        crate::explore::checking::replay_stopped_always(explorer, job, &mut report);
        return report;
    }
    super::report_original(
        explorer,
        checked,
        job,
        graph,
        assumption_check,
        annotated_temporal,
        symmetry_not_applied,
        parity,
        budget,
    )
}

struct BudgetReport {
    incomplete: bool,
    available: bool,
    stopped: bool,
}

pub(in crate::explore) struct BudgetPlacement {
    enabled: bool,
    reports: HashMap<String, BudgetReport>,
}

impl BudgetPlacement {
    pub(in crate::explore) fn new(options: &Options) -> Self {
        Self {
            enabled: options.budget.is_some(),
            reports: HashMap::default(),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::explore) fn report<'a>(
        &mut self,
        explorer: &Explorer<'a>,
        checked: &Checked,
        job: &Job,
        graph: &Graph<'a>,
        assumption_check: bool,
        annotated_temporal: bool,
        symmetry_not_applied: Option<&str>,
        parity: bool,
        budget: Option<&crate::budget::Incomplete>,
    ) -> JobReport {
        if !self.enabled || !graph.stopped_always.contains_key(&job.property) {
            return report_job(
                explorer,
                checked,
                job,
                graph,
                assumption_check,
                annotated_temporal,
                symmetry_not_applied,
                parity,
                budget,
            );
        }
        let original = super::report_original(
            explorer,
            checked,
            job,
            graph,
            assumption_check,
            annotated_temporal,
            symmetry_not_applied,
            parity,
            budget,
        );
        let baseline = BudgetReport {
            incomplete: original.incomplete.is_some(),
            available: takes_budget_report(&original),
            stopped: original.search_stopped(),
        };
        let report = if search_setup::always_stop::stopped(graph, budget)
            && search_setup::always_stop::safety_job(graph, job).is_some()
        {
            report_job(
                explorer,
                checked,
                job,
                graph,
                assumption_check,
                annotated_temporal,
                symmetry_not_applied,
                parity,
                budget,
            )
        } else {
            original
        };
        self.reports.insert(job.name.clone(), baseline);
        report
    }

    pub(in crate::explore) fn late(&mut self, job: &Job, stop: &Stop) {
        if !matches!(stop, Stop::Timeout)
            && let Some(report) = self.reports.get_mut(&job.name)
            && !report.stopped
        {
            report.incomplete = matches!(stop, Stop::Budget(_));
            report.available = report.incomplete;
        }
    }

    pub(in crate::explore) fn finish(
        &self,
        jobs: &[Job],
        reports: &mut [JobReport],
        options: &Options,
    ) {
        let Some(stop) = options.budget.as_ref().and_then(|budget| budget.details()) else {
            return;
        };
        let has_details = jobs.iter().zip(reports.iter()).any(|(job, report)| {
            self.reports
                .get(&job.name)
                .map_or(report.incomplete.is_some(), |original| original.incomplete)
        });
        if !has_details
            && let Some(index) = jobs.iter().zip(reports.iter()).rposition(|(job, report)| {
                self.reports
                    .get(&job.name)
                    .map_or(takes_budget_report(report), |original| original.available)
            })
            && !self.reports.contains_key(&jobs[index].name)
        {
            reports[index] = check_budget::stopped(&jobs[index], Some(stop.clone()), None);
        }
        if !reports.iter().any(|report| report.incomplete.is_some())
            && let Some(index) = reports.iter().rposition(takes_budget_report)
            && self.reports.contains_key(&jobs[index].name)
        {
            reports[index] = check_budget::stopped(&jobs[index], Some(stop), None);
        }
    }
}

pub(in crate::explore) fn finalize_error(
    jobs: &[Job],
    reports: &mut HashMap<String, JobReport>,
    graph: &Graph<'_>,
) {
    let names: HashSet<&str> = jobs.iter().map(|job| job.name.as_str()).collect();
    let mut group: Vec<_> = reports
        .iter_mut()
        .filter(|(name, _)| names.contains(name.as_str()))
        .map(|(_, report)| report)
        .collect();
    let _ = fail_unshown_error(&mut group, graph);
}

pub(in crate::explore) fn fail_unshown_error(
    reports: &mut [&mut JobReport],
    graph: &Graph<'_>,
) -> Option<String> {
    let error = graph.error.as_ref()?.to_string();
    let shown = reports.iter().any(|report| shows_error(report, &error));
    if shown {
        return None;
    }
    for report in reports.iter_mut() {
        mark_unshown_error(report, &error);
    }
    Some(error)
}

fn shows_error(report: &JobReport, error: &str) -> bool {
    !report.matched
        && report
            .error
            .as_deref()
            .is_some_and(|text| text.contains(error))
}

fn mark_unshown_error(report: &mut JobReport, error: &str) {
    if complete_match(report) {
        report.matched = false;
        mark_stop(report, format!("a runtime error: {error}"), None);
    }
}
