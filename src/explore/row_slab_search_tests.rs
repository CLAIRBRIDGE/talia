use super::*;
use crate::explore::{Explorer, Options, ValueArena, check_with_options, explore_graph};
use crate::{backend, check, parser};

fn model() -> String {
    let mut source = String::new();
    for at in 0..40 {
        source.push_str(&format!("state v{at}: Int\n"));
    }
    source.push_str("init {\n");
    for at in 0..40 {
        source.push_str(&format!("  v{at} = 100\n"));
    }
    source.push_str("}\n");
    for (name, variable) in [("a", "v0"), ("b", "v1")] {
        source.push_str(&format!(
            "action {name}_up {{\n  require {variable} < 299\n  next {{ {variable}' = {variable} + 1 }}\n}}\n\
             action {name}_down {{\n  require {variable} > 100\n  next {{ {variable}' = {variable} - 1 }}\n}}\n"
        ));
    }
    source.push_str(
        "step {\n  choose {\n    a_up\n    a_down\n    b_up\n    b_down\n  }\n}\n\
         invariant bounded { v0 <= 299 && v1 <= 299 }\n\
         spec main {\n  allow Deadlock\n  check bounded\n}\n",
    );
    source
}

#[test]
fn every_slab_is_unmapped_after_a_search_and_after_a_spill() {
    if !super::alone(
        module_path!(),
        "every_slab_is_unmapped_after_a_search_and_after_a_spill",
    ) {
        return;
    }
    let source = model();
    let checked = check::check(parser::parse("slabs.tal", &source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Slabs").unwrap();
    let before = mapped_slabs();
    for workers in [1, 4] {
        for memory_limit_mb in [None, Some(0)] {
            let options = Options {
                workers,
                memory_limit_mb,
                disabled_optimizations: crate::explore::DisabledOptimizations {
                    seen_disk: true,
                    ..Default::default()
                },
                ..Options::default()
            };
            reset_peak();
            let (report, spilled) = crate::explore::checking::check_with_limit_on_evaluation_stack(
                &compilation.source,
                &checked,
                &compilation.artifacts.jobs,
                None,
                true,
                &options,
            );
            let run = format!("{workers} workers, {memory_limit_mb:?}");
            assert_eq!(spilled, memory_limit_mb.is_some(), "{run}");
            assert!(report.jobs[0].matched, "{run}: {}", report.json());
            assert_eq!(report.jobs[0].states, Some(40_000), "{run}");
            assert_eq!(mapped_slabs(), before, "{run}");
            let peak = peak_slabs() - before;
            assert!(peak >= 1, "{run}: no slab");
            if workers == 1 && memory_limit_mb.is_none() {
                let scale = (2 << 20) / SLAB_BYTES;
                assert!(peak <= 4 * scale, "{run}: {peak} slabs at the peak");
            }
        }
    }
}

fn padding(source: &mut String, init: &mut String) {
    for at in 0..36 {
        source.push_str(&format!("state p{at}: Int\n"));
        init.push_str(&format!("    p{at} = 100\n"));
    }
}

fn compile(source: &str) -> (check::Checked, backend::Compilation) {
    let checked = check::check(parser::parse("slabs.tal", source).unwrap()).unwrap();
    let compilation = backend::compile(&checked, "Slabs").unwrap();
    (checked, compilation)
}

#[test]
fn initial_states_are_stored_in_slabs_once() {
    if !super::alone(module_path!(), "initial_states_are_stored_in_slabs_once") {
        return;
    }
    let (mut source, mut init) = (String::from("state a: Int\n"), String::new());
    padding(&mut source, &mut init);
    source.push_str(&format!(
        "init {{ choose x in 1..100000 {{\n    a = x\n{init}  }} }}\n\
         action stay {{\n  require a < 0\n  next {{ a' = a }}\n}}\n\
         step {{\n  choose {{\n    stay\n  }}\n}}\n\
         invariant positive {{ a > 0 }}\n\
         spec main {{\n  allow Deadlock\n  check positive\n}}\n"
    ));
    let (checked, compilation) = compile(&source);
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    let options = Options {
        workers: 1,
        ..Options::default()
    };
    set_enabled(true);
    let before = mapped_slabs();
    let graph = explore_graph(
        &explorer,
        "main",
        &compilation.artifacts.jobs,
        None,
        None,
        &options,
    );
    assert_eq!(graph.states.len(), 100_000);
    let rows: Vec<&EncodedState> = (0..100_000)
        .map(|id| graph.states.row(id).unwrap())
        .collect();
    assert!(
        rows.iter()
            .all(|row| matches!(row, EncodedState::Heap(block) if block.in_a_slab()))
    );
    let bytes: usize = rows.iter().map(|row| row.as_bytes().len()).sum();
    let slabs = mapped_slabs() - before;
    assert!(
        slabs <= bytes / SLAB_BYTES + 3,
        "{slabs} slabs for {bytes} bytes"
    );
    drop(graph);
    release_thread_slab();
}

#[test]
fn a_fingerprint_search_puts_only_waiting_rows_in_slabs() {
    if !super::alone(
        module_path!(),
        "a_fingerprint_search_puts_only_waiting_rows_in_slabs",
    ) {
        return;
    }
    let (mut source, mut init) = (String::from("state a: Int\nstate b: Int\n"), String::new());
    padding(&mut source, &mut init);
    source.push_str(&format!(
        "init {{\n  a = 0\n  b = 0\n{init}}}\n\
         derived kept = b <= 100\n\
         action spread_a {{\n  require a == 0 && b == 0\n  choose x in 1..1000 {{\n    next {{ a' = x }}\n  }}\n}}\n\
         action spread_b {{\n  require a > 0 && b == 0\n  choose y in 1..300 {{\n    next {{ b' = y }}\n  }}\n}}\n\
         step {{\n  choose {{\n    spread_a\n    spread_b\n  }}\n}}\n\
         invariant positive {{ a >= 0 }}\n\
         spec main {{\n  allow Deadlock\n  constraint kept\n  check positive\n}}\n"
    ));
    let (checked, compilation) = compile(&source);
    let options = Options {
        workers: 1,
        fingerprint: true,
        ..Options::default()
    };
    let before = mapped_slabs();
    reset_peak();
    let report = check_with_options(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        &options,
        true,
    );
    assert_eq!(report.jobs[0].states, Some(101_001));
    let peak = peak_slabs() - before;
    let scale = (2 << 20) / SLAB_BYTES;
    assert!(
        (5 * scale..=10 * scale).contains(&peak),
        "{peak} slabs at the peak"
    );
    assert_eq!(mapped_slabs(), before);
}
