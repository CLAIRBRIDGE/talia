use super::*;
use crate::{backend, check, parser};

#[test]
fn a_state_without_a_row_has_no_trace_and_no_rank() {
    let source = "state n: Int\ninit { n = 0 }\naction advance { require n < 4\n next { n' = n + 1 } }\nstep { advance }\ninvariant safe { n < 4 }\nspec main { allow Deadlock }\n";
    let checked = check::check(parser::parse("missing-row.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "MissingRow").unwrap();
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let options = Options {
        workers: 1,
        deterministic: true,
        ..Options::default()
    };
    let jobs = &compilation.artifacts.jobs;
    let mut graph = explore_graph(&explorer, "main", jobs, None, None, &options);
    assert_eq!(graph.states.len(), 5);
    assert!(read_graph_trace(&explorer, &graph, 4).is_ok());
    graph.parents.in_memory().truncate(4);
    let error = read_graph_trace(&explorer, &graph, 4)
        .unwrap_err()
        .to_string();
    assert!(error.contains("state 4 has no stored row"), "{error}");
    assert_eq!(graph_read::check_rank(&graph, 4), usize::MAX);
    assert!(read_graph_trace(&explorer, &graph, 3).is_ok());
    let report = check(&compilation.source, &checked, jobs);
    let found = report
        .jobs
        .iter()
        .find(|job| job.property == "safe")
        .unwrap()
        .clone();
    assert_eq!(found.actual, Actual::Counterexample);
    let unread = with_trace(found, read_graph_trace(&explorer, &graph, 4).map(Some));
    assert_eq!(
        (&unread.actual, unread.matched),
        (&Actual::ToolError, false)
    );
    assert_eq!(
        unread.error.as_deref(),
        Some(
            "a Counterexample of safe was found at state 4, and its trace cannot be read: \
             state 4 has no stored row; the state table ends before it"
        )
    );
    let fault = with_trace(unread, Err("a clause cannot be read".to_string().into()));
    assert_eq!(fault.error.as_deref(), Some("a clause cannot be read"));
}
