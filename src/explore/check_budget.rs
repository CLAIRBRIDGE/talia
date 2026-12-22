use super::*;
impl<'a> Explorer<'a> {
    pub(crate) fn bound_bindings(
        &self,
        scenario: &str,
    ) -> Result<Vec<(SymbolId, Value<'a>)>, RuntimeError> {
        let environment = self.scenario_environment(scenario)?;
        Ok(self
            .model
            .parameters
            .iter()
            .filter_map(|s| environment[s.0].map(|v| (*s, v)))
            .collect())
    }
    pub(crate) fn bound_constant(
        &self,
        scenario: &str,
        expression: ExprId,
    ) -> Result<Value<'a>, RuntimeError> {
        let mut environment = self.scenario_environment(scenario)?;
        self.eval(expression, None, &mut environment)
    }
}
pub(super) fn stopped(
    job: &Job,
    incomplete: Option<crate::budget::Incomplete>,
    own: Option<(u64, usize)>,
) -> JobReport {
    let mut report = trace::interrupted_jobs(std::slice::from_ref(job), "native", None).remove(0);
    report.error = None;
    report.reason = Some(
        if incomplete.is_some() {
            "budget exhausted"
        } else {
            "not run after budget stop"
        }
        .into(),
    );
    report.actual = if incomplete.is_some() {
        Actual::NotChecked
    } else {
        Actual::NotRun
    };
    report.states = own
        .map(|(states, _)| states)
        .or(incomplete.as_ref().map(|stop| stop.states));
    report.transitions = own
        .map(|(_, transitions)| transitions)
        .or(incomplete.as_ref().map(|stop| stop.transitions as usize));
    report.incomplete = incomplete;
    report
}
pub(super) fn exported(
    graphs: &BTreeMap<(String, String, bool), Graph<'_>>,
    requested: bool,
    limit: Option<usize>,
) -> (
    Option<(crate::budget::Graph, graph_capture::RowMaps)>,
    Option<String>,
) {
    let omitted = |why: &str| (None, Some(why.into()));
    if !requested {
        return omitted("not_requested");
    }
    if graphs.values().any(|g| {
        g.incomplete || g.timed_out || g.interrupted || g.error.is_some() || g.stopped_job.is_some()
    }) {
        return omitted("incomplete");
    }
    if trace::interrupted() {
        return omitted(stopped_graph());
    }
    match graph_capture::merge(graphs, limit) {
        Ok(merged) => (Some(merged), None),
        Err(graph_capture::Omitted::Incomplete) => omitted("incomplete"),
        Err(graph_capture::Omitted::TooLarge) => omitted("too_many_states"),
        Err(graph_capture::Omitted::Stopped) => omitted(stopped_graph()),
    }
}

pub(crate) fn stopped_graph() -> &'static str {
    if trace::stopped_by_memory() {
        "memory_limit"
    } else {
        "interrupted"
    }
}

pub(super) fn graph_traces(
    jobs: &[Job],
    grouped: &BTreeMap<(String, String, bool), Vec<Job>>,
    reports: &[JobReport],
    rows: &graph_capture::RowMaps,
) -> Vec<crate::budget::GraphTrace> {
    let key_of = grouped
        .iter()
        .flat_map(|(key, jobs)| jobs.iter().map(move |job| (job.name.as_str(), key)))
        .collect::<HashMap<_, _>>();
    jobs.iter()
        .zip(reports)
        .filter_map(|(job, report)| {
            let stored = report.trace.as_ref()?.stored.0.as_ref()?;
            let rows = rows.get(key_of.get(job.name.as_str())?)?;
            Some(crate::budget::GraphTrace {
                property: report.property.clone(),
                scenario: report.scenario.clone(),
                states: stored
                    .iter()
                    .map(|id| id.and_then(|id| rows.get(id).copied().flatten()))
                    .collect(),
            })
        })
        .collect()
}
