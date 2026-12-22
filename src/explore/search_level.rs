use super::*;

pub(super) enum End {
    Normal,
    Deadlock,
    Error(RuntimeError),
    TimedOut,
}

pub(super) struct SourceEnd {
    pub(super) id: usize,
    constraints: Vec<String>,
    sites: Vec<(bool, u32, u32)>,
    end: End,
}

pub(super) struct Batch<'a> {
    pub(super) candidates: Vec<(usize, successor::Successor<'a>)>,
    pub(super) sources: std::collections::VecDeque<SourceEnd>,
}

pub(super) fn candidates<'a>(
    explorer: &Explorer<'a>,
    graph: &mut Graph<'a>,
    expanded_level: ExpandedLevel<'a>,
) -> Option<Batch<'a>> {
    if crate::trace::interrupted() {
        graph.interrupted = true;
        return None;
    }
    if expanded_level.memory_exceeded {
        graph.error = Some(engine_error(
            explorer,
            format!("memory limit reached at {} states", graph.states.len()),
        ));
        graph.transitions_by_site.merge(expanded_level.site_counts);
        return None;
    }
    let mut batch = Batch {
        candidates: Vec::new(),
        sources: std::collections::VecDeque::new(),
    };
    let mut saw_error = false;
    for expansion in expanded_level.expansions {
        let id = expansion.id;
        let (end, last) = match expansion.successors {
            Err(RuntimeError {
                stop: Some(cause), ..
            }) => {
                cause.record(graph);
                graph.transitions_by_site.merge(expanded_level.site_counts);
                return None;
            }
            Err(error) => {
                saw_error = true;
                (End::Error(error), true)
            }
            Ok(_) if expansion.timed_out => (End::TimedOut, true),
            Ok(successors) => {
                let deadlock = !transitions::has_step(
                    successors.iter().map(|successor| &successor.transition),
                ) && expansion.failed_constraints.is_empty();
                batch
                    .candidates
                    .extend(successors.into_iter().map(|successor| (id, successor)));
                (if deadlock { End::Deadlock } else { End::Normal }, false)
            }
        };
        batch.sources.push_back(SourceEnd {
            id,
            constraints: expansion.failed_constraints,
            sites: expansion.sites,
            end,
        });
        if last {
            break;
        }
    }
    if expanded_level.timed_out || graph.timed_out {
        let cause = explorer
            .stop
            .and_then(|stop| stop.cause(graph.deadline, false))
            .unwrap_or(StopCause::Timeout);
        cause.record(graph);
        if !saw_error || !cause.is_clock(explorer.stop) {
            for source in batch.sources {
                graph.transitions_by_site.add_rows(&source.sites);
            }
            return None;
        }
    }
    Some(batch)
}

pub(super) fn record_deadlock(
    explorer: &Explorer<'_>,
    scenario: &str,
    jobs: &[Job],
    options: &Options,
    graph: &mut Graph<'_>,
    source: &SourceEnd,
) -> bool {
    if !matches!(source.end, End::Deadlock) {
        return false;
    }
    record_deadlock_id(explorer, scenario, jobs, options, graph, source.id)
}

fn record_deadlock_id(
    explorer: &Explorer<'_>,
    scenario: &str,
    jobs: &[Job],
    options: &Options,
    graph: &mut Graph<'_>,
    id: usize,
) -> bool {
    if graph.action_stopped.contains(&id) || graph.deadlock.is_some() {
        return false;
    }
    graph.deadlock = Some(id);
    options.stop_at_first
        && graph.stopped_job.is_none()
        && jobs
            .iter()
            .find(|job| job.scenario == scenario && !allows_deadlock(explorer.checked, &job.spec))
            .is_some_and(|job| search_lifecycle::stop_job(graph, options, job))
}

fn record_error(options: &Options, graph: &mut Graph<'_>, id: usize, error: RuntimeError) {
    super::worker_search::stop_trace::error_at_state(
        options,
        super::worker_search::stop_trace::ErrorKind::Expansion,
        id,
        || error.to_string(),
    );
    graph.error_rank = Some(id + 1);
    graph.error = Some(error);
}

pub(super) fn record_pending_error(
    options: &Options,
    graph: &mut Graph<'_>,
    sources: &mut std::collections::VecDeque<SourceEnd>,
) {
    while let Some(source) = sources.pop_front() {
        if let End::Error(error) = source.end {
            record_error(options, graph, source.id, error);
            break;
        }
    }
}

pub(super) fn close_source(
    explorer: &Explorer<'_>,
    scenario: &str,
    jobs: &[Job],
    options: &Options,
    graph: &mut Graph<'_>,
    source: SourceEnd,
) -> bool {
    graph.transitions_by_site.add_rows(&source.sites);
    let id = source.id;
    if !source.constraints.is_empty() {
        graph.constraint_stopped.insert(id);
    }
    match source.end {
        End::Normal => false,
        End::Deadlock => record_deadlock_id(explorer, scenario, jobs, options, graph, id),
        End::Error(error) => {
            record_error(options, graph, id, error);
            true
        }
        End::TimedOut => {
            graph.timed_out = true;
            true
        }
    }
}

pub(super) fn sites_of(graph: &mut Graph<'_>, source: &SourceEnd) {
    graph.transitions_by_site.add_rows(&source.sites);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn level_fixture<'a>(
        compiled: &'a crate::backend::Compilation,
        checked: &'a Checked,
        arena: &'a ValueArena,
        options: &'a Options,
        started: Instant,
    ) -> (Explorer<'a>, Graph<'a>) {
        let mut explorer = Explorer::new(&compiled.source, checked, arena);
        explorer.stop = Some(StopContext::new(options, started, None));
        let graph = search_setup::prepare(
            &explorer,
            "main",
            &compiled.artifacts.jobs,
            None,
            options,
            started,
            None,
        )
        .unwrap_or_else(|_| panic!("initial state"))
        .graph;
        (explorer, graph)
    }

    #[test]
    fn pending_error_is_recovered_only_for_clock_stops() {
        let options = Options {
            budget: Some(Arc::new(
                crate::budget::Budget::new(Some(1), Some(60000)).unwrap(),
            )),
            ..Options::default()
        };
        let stop = Some(StopContext::new(&options, Instant::now(), None));
        assert!(StopCause::Timeout.is_clock(stop));
        for cause in [
            StopCause::Memory,
            StopCause::Signal,
            StopCause::Cancelled,
            StopCause::States,
            StopCause::Duration,
            StopCause::Budget,
        ] {
            assert!(!cause.is_clock(stop));
        }
        let budget = options.budget.as_ref().unwrap();
        assert!(budget.take_state());
        assert!(!budget.take_state());
        assert!(!StopCause::Budget.is_clock(stop));
        budget.test_expire_time_budget();
        assert!(StopCause::Budget.is_clock(stop));
    }

    #[test]
    fn stop_context_budget_wins_over_an_expired_expansion_deadline() {
        let source = "state x: Int\ninit { x = 1 }\nstep { next {} }\nspec main { allow Deadlock }";
        let checked =
            crate::check::check(crate::parser::parse("level.tal", source).unwrap()).unwrap();
        let compiled = crate::backend::compile(&checked, "Level").unwrap();
        let options = Options {
            budget: Some(Arc::new(
                crate::budget::Budget::new(None, Some(60000)).unwrap(),
            )),
            ..Options::default()
        };
        let arena = ValueArena::default();
        let started = Instant::now();
        let (explorer, mut graph) = level_fixture(&compiled, &checked, &arena, &options, started);
        options.budget.as_ref().unwrap().test_expire_time_budget();
        let level = ExpandedLevel {
            timed_out: true,
            memory_exceeded: false,
            site_counts: SiteCounts::new(&explorer),
            expansions: vec![Expansion {
                id: 0,
                successors: Err(explorer.poll_stop().unwrap_err()),
                timed_out: true,
                failed_constraints: vec![],
                sites: vec![],
            }],
        };
        assert!(candidates(&explorer, &mut graph, level).is_none());
        assert!(graph.incomplete && !graph.timed_out && graph.error.is_none());
    }

    #[test]
    fn earlier_expansion_error_survives_a_later_timeout_in_the_same_level() {
        let source = "state x: Int\ninit { x = 1 }\nstep { next {} }\nspec main { allow Deadlock }";
        let checked =
            crate::check::check(crate::parser::parse("level.tal", source).unwrap()).unwrap();
        let compiled = crate::backend::compile(&checked, "Level").unwrap();
        let options = Options::default();
        let arena = ValueArena::default();
        let started = Instant::now();
        let (explorer, mut graph) = level_fixture(&compiled, &checked, &arena, &options, started);
        let error = engine_error(&explorer, "division requires a positive divisor".into());
        let level = ExpandedLevel {
            timed_out: true,
            memory_exceeded: false,
            site_counts: SiteCounts::new(&explorer),
            expansions: vec![
                Expansion {
                    id: 0,
                    successors: Err(error),
                    timed_out: false,
                    failed_constraints: vec![],
                    sites: vec![],
                },
                Expansion {
                    id: 1,
                    successors: Ok(vec![]),
                    timed_out: true,
                    failed_constraints: vec![],
                    sites: vec![],
                },
            ],
        };
        let mut batch = candidates(&explorer, &mut graph, level).expect("keeps earlier error");
        assert!(graph.timed_out);
        assert_eq!(batch.sources.len(), 1);
        let source_end = batch.sources.pop_front().unwrap();
        assert!(close_source(
            &explorer,
            "main",
            &compiled.artifacts.jobs,
            &options,
            &mut graph,
            source_end,
        ));
        assert_eq!(graph.error_rank, Some(1));
        assert!(
            graph
                .error
                .as_ref()
                .is_some_and(|err| err.message.contains("division"))
        );
    }

    #[test]
    fn earlier_expansion_error_survives_an_expired_time_budget_in_the_same_level() {
        let source = "state x: Int\ninit { x = 1 }\nstep { next {} }\nspec main { allow Deadlock }";
        let checked =
            crate::check::check(crate::parser::parse("level.tal", source).unwrap()).unwrap();
        let compiled = crate::backend::compile(&checked, "Level").unwrap();
        let options = Options {
            budget: Some(Arc::new(
                crate::budget::Budget::new(None, Some(60000)).unwrap(),
            )),
            ..Options::default()
        };
        let arena = ValueArena::default();
        let started = Instant::now();
        let (explorer, mut graph) = level_fixture(&compiled, &checked, &arena, &options, started);
        options.budget.as_ref().unwrap().test_expire_time_budget();
        let error = engine_error(&explorer, "division requires a positive divisor".into());
        let level = ExpandedLevel {
            timed_out: true,
            memory_exceeded: false,
            site_counts: SiteCounts::new(&explorer),
            expansions: vec![
                Expansion {
                    id: 0,
                    successors: Err(error),
                    timed_out: false,
                    failed_constraints: vec![],
                    sites: vec![],
                },
                Expansion {
                    id: 1,
                    successors: Ok(vec![]),
                    timed_out: true,
                    failed_constraints: vec![],
                    sites: vec![],
                },
            ],
        };
        let mut batch = candidates(&explorer, &mut graph, level).expect("keeps earlier error");
        assert!(graph.incomplete && !graph.timed_out);
        record_pending_error(&options, &mut graph, &mut batch.sources);
        assert_eq!(graph.error_rank, Some(1));
        assert!(graph.error.is_some());
    }

    #[test]
    fn same_source_error_is_not_masked_when_deadline_expires() {
        let source = "state x: Int\ninit { x = 1 }\nstep { next {} }\nspec main { allow Deadlock }";
        let checked =
            crate::check::check(crate::parser::parse("level.tal", source).unwrap()).unwrap();
        let compiled = crate::backend::compile(&checked, "Level").unwrap();
        let options = Options::default();
        let arena = ValueArena::default();
        let started = Instant::now();
        let (explorer, mut graph) = level_fixture(&compiled, &checked, &arena, &options, started);
        let error = engine_error(&explorer, "division requires a positive divisor".into());
        let level = ExpandedLevel {
            timed_out: true,
            memory_exceeded: false,
            site_counts: SiteCounts::new(&explorer),
            expansions: vec![Expansion {
                id: 0,
                successors: Err(error),
                timed_out: true,
                failed_constraints: vec![],
                sites: vec![],
            }],
        };
        let mut batch = candidates(&explorer, &mut graph, level).expect("keeps same-source error");
        record_pending_error(&options, &mut graph, &mut batch.sources);
        assert!(graph.timed_out);
        assert_eq!(graph.error_rank, Some(1));
        assert!(graph.error.is_some());
    }

    #[test]
    fn concurrent_timeout_and_earlier_error_respects_parity_and_non_parity_reporting() {
        let source = "state x: Int\ninit { x = 1 }\nstep { next {} }\ninvariant ok { x < 10 }\nspec main { allow Deadlock }";
        let checked =
            crate::check::check(crate::parser::parse("level.tal", source).unwrap()).unwrap();
        let compiled = crate::backend::compile(&checked, "Level").unwrap();
        let options = Options {
            budget: Some(Arc::new(
                crate::budget::Budget::new(None, Some(60000)).unwrap(),
            )),
            ..Options::default()
        };
        let arena = ValueArena::default();
        let started = Instant::now();
        let (explorer, mut graph) = level_fixture(&compiled, &checked, &arena, &options, started);
        graph.timed_out = true;
        graph.error_rank = Some(1);
        graph.error = Some(engine_error(
            &explorer,
            "division requires a positive divisor".into(),
        ));
        let job = compiled
            .artifacts
            .jobs
            .iter()
            .find(|job| job.property == "ok")
            .unwrap();
        let non_parity = report_job(
            &explorer, &checked, job, &graph, false, false, None, false, None,
        );
        assert_eq!(non_parity.actual, Actual::Timeout);
        let parity = report_job(
            &explorer, &checked, job, &graph, false, false, None, true, None,
        );
        assert_eq!(parity.actual, Actual::ToolError);
        options.budget.as_ref().unwrap().test_expire_time_budget();
        let budget = options.budget.as_ref().unwrap().details();
        let parity_budget = report_job(
            &explorer,
            &checked,
            job,
            &graph,
            false,
            false,
            None,
            true,
            budget.as_ref(),
        );
        assert_eq!(parity_budget.actual, Actual::NotChecked);
    }
}
