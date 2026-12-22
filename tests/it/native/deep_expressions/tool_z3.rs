use super::*;

#[test]
#[ignore = "opt-in large deep expression matrix: run with --ignored"]
fn symbolic_handles_large_deep_and_graph_models() {
    live_engine_handles_large_deep_and_graph_models("symbolic");
}
