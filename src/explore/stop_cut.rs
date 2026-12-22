use super::*;

pub(in crate::explore) fn search_complete(graph: &Graph<'_>) -> bool {
    search_setup::seals_log(graph) || graph.liveness_cut
}

pub(in crate::explore) fn interrupt_keeps_result(graph: &Graph<'_>, job: &Job) -> bool {
    !options::checks_liveness(job) && search_complete(graph)
}

pub(in crate::explore) fn keeps_after_cut(
    graph: &Graph<'_>,
    job: &Job,
    budget: Option<&crate::budget::Incomplete>,
) -> bool {
    graph.liveness_cut
        && !options::checks_liveness(job)
        && graph.error.is_none()
        && graph.stopped_job.is_none()
        && (budget.is_some() || (!graph.incomplete && (graph.timed_out || graph.interrupted)))
}

pub(in crate::explore) fn stop_for_job(
    graph: &Graph<'_>,
    job: &Job,
    budget: Option<&crate::budget::Incomplete>,
) -> Option<Stop> {
    let stop = Stop::of(graph, budget)?;
    (!keeps_after_cut(graph, job, budget)).then_some(stop)
}

#[cfg(test)]
#[path = "stop_cut_tests.rs"]
mod tests;
