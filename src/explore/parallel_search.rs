use super::*;

#[inline(always)]
pub(super) fn run<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    jobs: &[Job],
    symmetry: Option<&SymmetryGroup>,
    limit: Option<ExploreLimit<'_>>,
    options: &Options,
    started: Instant,
    prepared: search_setup::Prepared<'a>,
) -> Graph<'a> {
    if prepared.graph.stopped_always.is_empty() {
        ordered_search::run::<true, false>(
            explorer, scenario, jobs, symmetry, limit, options, started, prepared,
        )
    } else {
        ordered_search::run::<true, true>(
            explorer, scenario, jobs, symmetry, limit, options, started, prepared,
        )
    }
}
