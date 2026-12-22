use super::*;

fn check_fair(source: &str, expect_conditions: Option<usize>) {
    let (checked, compilation) = compile(source);
    let jobs = &compilation.artifacts.jobs;
    for workers in [1, 4] {
        for parity in [false, true] {
            for disabled in [
                DisabledOptimizations::default(),
                DisabledOptimizations::all(),
            ] {
                let arena = crate::explore::checking::switched_arena(disabled);
                let mut explorer = Explorer::new(&compilation.source, &checked, &arena);
                crate::explore::checking::apply_switches(&mut explorer, disabled);
                let options = Options {
                    workers,
                    tlc_parity: parity,
                    disabled_optimizations: disabled,
                    ..Options::default()
                };
                if let Some(expected) = expect_conditions {
                    assert_eq!(
                        liveness::fairness(&explorer, "main", "main")
                            .unwrap()
                            .0
                            .len(),
                        expected
                    );
                }
                let mut graph = explore_graph(&explorer, "main", jobs, None, None, &options);
                assert!(graph.error.is_none(), "{:?}", graph.error);
                assert!(graph.stopped_always["small_t"]);
                assert!(graph.properties.contains_key("small_t"));
                let completed = report(&explorer, &checked, jobs, &graph, "small_t", None, parity);
                assert_eq!(completed.actual, Actual::Counterexample, "{completed:#?}");
                let recorded = graph.properties.remove("small_t").unwrap();
                graph.stopped_always.clear();
                let original = report(&explorer, &checked, jobs, &graph, "small_t", None, parity);
                assert_eq!(
                    serde_json::to_value(&completed).unwrap(),
                    serde_json::to_value(original).unwrap()
                );
                graph.stopped_always.insert("small_t".into(), true);
                graph.properties.insert("small_t".into(), recorded);
                for kind in ["timeout", "interrupt", "max_states", "disk"] {
                    inject(&mut graph, kind, &explorer);
                    let details = budget(&graph, "max_states");
                    let temporal = report(
                        &explorer,
                        &checked,
                        jobs,
                        &graph,
                        "small_t",
                        (kind == "max_states").then_some(&details),
                        parity,
                    );
                    assert_eq!(temporal.actual, Actual::Counterexample);
                    assert!(temporal.trace.as_ref().unwrap().end.is_none());
                    assert!(temporal.replay.as_ref().unwrap().checked, "{temporal:#?}");
                }
            }
        }
    }
}

#[test]
fn always_state_fair_models_keep_stopped_and_completed_results() {
    for source in [
        include_str!("../../tests/fixtures/always-stop/fair1.tal"),
        include_str!("../../tests/fixtures/always-stop/fair2.tal"),
        include_str!("../../tests/fixtures/always-stop/fair3.tal"),
        include_str!("../../tests/fixtures/always-stop/fair4.tal"),
    ] {
        check_fair(source, Some(1));
    }
}

#[test]
fn always_state_fair_variants_keep_state_failures() {
    let source = include_str!("../../tests/fixtures/always-stop/fair1.tal");
    for (source, conditions) in [
        (source.replace("fair up", "fair up\n  strong fair idle"), 2),
        (
            source.replace("fair up", "fair up\n  action constraint x' < 6"),
            1,
        ),
        (source.replace("fair up", "fair up\n  allow Deadlock"), 1),
        (
            source
                .replace("action up {", "action up(k: Int) {")
                .replace("    up\n", "    choose k in 1..2 { up(k) }\n"),
            2,
        ),
        (source.replace("    idle\n", ""), 1),
        (
            source
                .replace("    idle\n", "")
                .replace("fair up", "fair up\n  allow Deadlock"),
            1,
        ),
    ] {
        check_fair(&source, Some(conditions));
    }
}

#[test]
fn always_state_empty_fair_expansion_is_eligible() {
    let source = include_str!("../../tests/fixtures/always-stop/fair1.tal")
        .replace(
            "action idle {",
            "action unused(k: Int) { next { x' = x + k } }\naction idle {",
        )
        .replace(
            "    idle\n",
            "    idle\n    choose pool in {set.empty()} {\n      choose k in pool { unused(k) }\n    }\n",
        )
        .replace("fair up", "fair unused");
    check_fair(&source, Some(0));
}
