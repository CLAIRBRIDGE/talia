use super::*;
use crate::{backend, check, parser};

const SOURCE: &str = include_str!("../../tests/fixtures/seen_disk/u3_graph_state.tal");

fn counts(limit: usize, workers: usize, sorted: bool) -> Vec<(String, Option<u64>, Option<usize>)> {
    let checked = check::check(parser::parse("u3.tal", SOURCE).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let cancelled = AtomicBool::new(false);
    let report = checking::check_with_limit(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        Some(ExploreLimit {
            max_duration: Duration::from_secs(60),
            max_states: limit,
            cancelled: &cancelled,
        }),
        false,
        &Options {
            workers,
            deterministic: true,
            disabled_optimizations: DisabledOptimizations {
                deterministic_at_once: sorted,
                ..DisabledOptimizations::default()
            },
            ..Options::default()
        },
    );
    report
        .jobs
        .iter()
        .map(|job| (job.property.clone(), job.states, job.transitions))
        .collect()
}

#[test]
fn the_library_limit_cuts_a_level_like_the_sorted_protocol() {
    for limit in 2..=7 {
        for workers in [1, 4] {
            assert_eq!(
                counts(limit, workers, false),
                counts(limit, workers, true),
                "limit {limit}, {workers} workers"
            );
        }
    }
}
