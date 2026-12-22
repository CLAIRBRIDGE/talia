use super::*;

#[path = "ordered_memory.rs"]
mod ordered_memory;

#[path = "ordered_search.rs"]
mod ordered_search;
#[path = "search_level.rs"]
mod search_level;
#[path = "search_lifecycle.rs"]
mod search_lifecycle;

#[path = "parallel_publication.rs"]
mod parallel_publication;
#[path = "parallel_search.rs"]
mod parallel_search;

#[path = "transition_counts.rs"]
mod transition_counts;
#[path = "worker_search.rs"]
mod worker_search;
#[cfg(all(feature = "native", not(target_arch = "wasm32")))]
pub(super) use worker_search::stop_atoms_for_test;

pub(super) fn explore_graph<'a>(
    explorer: &Explorer<'a>,
    scenario: &str,
    jobs: &[Job],
    symmetry: Option<&SymmetryGroup>,
    limit: Option<ExploreLimit<'_>>,
    options: &Options,
) -> Graph<'a> {
    let started = explorer.stop.map_or_else(Instant::now, |stop| stop.started);
    let limited_options;
    let options = if limit.is_some() && !options.disabled_optimizations.edge_ids_at_once {
        limited_options = Options {
            disabled_optimizations: DisabledOptimizations {
                edge_ids_at_once: true,
                ..options.disabled_optimizations
            },
            ..options.clone()
        };
        &limited_options
    } else {
        options
    };
    let prepared =
        match search_setup::prepare(explorer, scenario, jobs, symmetry, options, started, limit) {
            Ok(prepared) => prepared,
            Err(graph) => {
                crate::spec_trace::spec_path!("prepare_error");
                return graph;
            }
        };
    crate::spec_trace::spec_path!(
        "explore_graph",
        workers = options.workers,
        needs_liveness = prepared.needs_liveness,
        fairness = prepared.fairness_conditions.len(),
        deterministic = options.deterministic,
        tlc_parity = options.tlc_parity,
        graph = options.graph,
    );
    if prepared.worker_path {
        crate::spec_trace::spec_path!("worker_search");
        return worker_search::run(
            explorer, scenario, jobs, symmetry, limit, options, started, prepared,
        );
    }
    if parallel_publication::deterministic_turned_it_off(options, &prepared) {
        super::optimize::turned_off_by_deterministic(
            scenario,
            "parallel publication",
            super::optimize::PARALLEL_PUBLICATION_OFF,
        );
    }
    if parallel_publication::enabled(options, &prepared) {
        crate::spec_trace::spec_path!("parallel_search");
        return parallel_search::run(
            explorer, scenario, jobs, symmetry, limit, options, started, prepared,
        );
    }
    crate::spec_trace::spec_path!("ordered_search");
    if prepared.graph.stopped_always.is_empty() {
        ordered_search::run::<false, false>(
            explorer, scenario, jobs, symmetry, limit, options, started, prepared,
        )
    } else {
        ordered_search::run::<false, true>(
            explorer, scenario, jobs, symmetry, limit, options, started, prepared,
        )
    }
}

pub(super) fn at_once_engine(options: &Options, needs_liveness: bool) -> bool {
    cfg!(all(feature = "native", not(target_arch = "wasm32")))
        && (!options.fingerprint
            || ((options.graph || worker_search::discovery::discovery_modes(options))
                && !needs_liveness))
        && options.seen_disk_possible()
}

pub(super) fn takes_worker_path(
    explorer: &Explorer<'_>,
    jobs: &[Job],
    options: &Options,
    needs_liveness: bool,
    has_view: bool,
) -> bool {
    let view_probe = search_setup::view_probe_for(explorer, jobs, options, has_view);
    let edge_data = options.graph || needs_liveness || view_probe;
    (!(worker_search::discovery::discovery_modes(options) || edge_data)
        || worker_search::discovery::at_once_route(options, needs_liveness, view_probe)
        || (!edge_data
            && worker_search::discovery::discovery_modes(options)
            && super::optimize::sorted_reason(options, false).is_none()
            && at_once_engine(options, false))
        || worker_search::discovery::ram_discovery_for(options, edge_data)
        || worker_search::discovery::discovery_possible(options))
        && !(view_probe && options.fingerprint)
}

#[cfg(test)]
#[path = "worker_loop_tests.rs"]
mod worker_loop_tests;

fn predecessor<'a, 'm>(
    explorer: &Explorer<'a>,
    memo: &'m mut HashMap<usize, State<'a>>,
    id: usize,
    encoded: &EncodedState,
) -> &'m State<'a> {
    memo.entry(id).or_insert_with(|| {
        #[cfg(test)]
        PREDECESSOR_DECODES.with(|count| count.set(count.get() + 1));
        encoded.decode_in(explorer)
    })
}

#[cfg(test)]
thread_local! {
    static PREDECESSOR_DECODES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
#[test]
fn audit15_predecessor_decode_is_shared_across_edges_and_checks() {
    use crate::{backend, check, parser};
    let entries = (0..100)
        .map(|n| format!("{n}: {n}"))
        .collect::<Vec<_>>()
        .join(", ");
    let mut source = format!(
        "state n: Int\nstate values: Map(Int, Int)\ninit {{ n = 0\n values = {{{entries}}} }}\n"
    );
    for n in 0..24 {
        source.push_str(&format!(
            "action edge{n} {{ require n == 0\n next {{ n' = 1 }} }}\n"
        ));
    }
    source.push_str("step { choose {\n");
    for n in 0..24 {
        source.push_str(&format!("edge{n}\n"));
    }
    source.push_str("} }\ninvariant monotone { n' >= n }\ntemporal bounded { always { n <= 1 } }\nspec main { allow Deadlock }\n");
    let checked = check::check(parser::parse("predecessor.tal", &source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Predecessor").unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    PREDECESSOR_DECODES.with(|count| count.set(0));
    let graph = explore_graph(
        &explorer,
        "main",
        &compilation.artifacts.jobs,
        None,
        None,
        &Options {
            deterministic: true,
            workers: 1,
            disabled_optimizations: DisabledOptimizations {
                seen_disk: true,
                ..Default::default()
            },
            ..Options::default()
        },
    );
    assert!(graph.error.is_none(), "{:?}", graph.error);
    assert_eq!(graph.states.len(), 2);
    assert!(graph.step_properties.is_empty());
    PREDECESSOR_DECODES.with(|count| assert_eq!(count.get(), 1));
}
