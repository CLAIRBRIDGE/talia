use super::*;
use std::cell::RefCell;

type Inputs = [usize; 6];
thread_local! {
    static OBSERVED: RefCell<Option<Vec<(String, Inputs)>>> = const { RefCell::new(None) };
    static EXPIRE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub(in crate::explore) fn observe_inputs(
    explorer: &Explorer<'_>,
    state: &State<'_>,
    environment: &Environment<'_>,
    cache: &EvalCache<'_>,
    kind: &str,
    deadline: &mut Option<Instant>,
) {
    OBSERVED.with(|observed| {
        if let Some(observed) = observed.borrow_mut().as_mut() {
            observed.push((
                kind.into(),
                [
                    explorer as *const _ as usize,
                    explorer.arena as *const _ as usize,
                    state as *const _ as usize,
                    environment as *const _ as usize,
                    cache as *const _ as usize,
                    state
                        .0
                        .first()
                        .and_then(Value::storage_arena)
                        .map_or(0, |arena| arena as *const _ as usize),
                ],
            ));
        }
    });
    if kind == "invariant" && EXPIRE.with(|expire| expire.replace(false)) {
        *deadline = Some(Instant::now());
    }
}

fn compile(source: &str) -> (Checked, crate::backend::Compilation) {
    let checked = crate::check::check(crate::parser::parse("inputs.tal", source).unwrap()).unwrap();
    let compilation = crate::backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

#[test]
fn always_state_search_values_and_switches() {
    let source = "const items = 0..3\nstate seen: Set(Int)\ninit { seen = {} }\naction add { choose item in items { next { seen' = seen union {item} } } }\nstep { add }\ninvariant small_i { seen != {99} }\ntemporal small_t { always { seen != {99} } }\nspec main { allow Deadlock }\n";
    let (checked, compilation) = compile(source);
    for disabled in [
        DisabledOptimizations::default(),
        DisabledOptimizations::all(),
    ] {
        let arena = crate::explore::checking::switched_arena(disabled);
        let mut explorer = Explorer::new(&compilation.source, &checked, &arena);
        crate::explore::checking::apply_switches(&mut explorer, disabled);
        OBSERVED.with(|observed| *observed.borrow_mut() = Some(vec![]));
        let graph = explore_graph(
            &explorer,
            "main",
            &compilation.artifacts.jobs,
            None,
            None,
            &Options {
                workers: 1,
                disabled_optimizations: DisabledOptimizations {
                    seen_disk: true,
                    ..disabled
                },
                ..Options::default()
            },
        );
        assert!(graph.error.is_none());
        let observed = OBSERVED.with(|observed| observed.borrow_mut().take().unwrap());
        assert_eq!(observed.len(), graph.states.len() * 2);
        for pair in observed.as_chunks::<2>().0 {
            assert_eq!(pair[0].0, "invariant");
            assert_eq!(pair[1].0, "stopped_always");
            assert_eq!(pair[0].1, pair[1].1);
            assert_eq!(pair[1].1[0], &explorer as *const _ as usize);
            assert_eq!(pair[1].1[1], &arena as *const _ as usize);
            assert_ne!(pair[1].1[5], 0);
        }
    }
}

#[test]
fn always_state_property_group_finishes_after_deadline() {
    let source = "state x: Int\ninit { x = 7 }\naction idle { next { x' = x } }\nstep { idle }\ninvariant small_i { x < 5 }\ntemporal small_t { always { x < 5 } }\nspec main { expect Counterexample for small_i, small_t }\n";
    let (checked, compilation) = compile(source);
    let arena = ValueArena::default();
    let explorer = Explorer::new(&compilation.source, &checked, &arena);
    EXPIRE.with(|expire| expire.set(true));
    let graph = explore_graph(
        &explorer,
        "main",
        &compilation.artifacts.jobs,
        None,
        None,
        &Options {
            disabled_optimizations: DisabledOptimizations {
                seen_disk: true,
                ..DisabledOptimizations::default()
            },
            ..Options::default()
        },
    );
    assert!(graph.timed_out);
    assert_eq!(graph.properties["small_i"], 0);
    assert_eq!(graph.properties["small_t"], 0);
}
