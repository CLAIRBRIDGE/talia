use super::*;
use crate::{backend, check, modules};

const MODELS: [&str; 8] = [
    "tests/self/view/trace_steps.tal",
    "tests/self/view/merge_count.tal",
    "tests/self/view/tlc_atom_place.tal",
    "tests/self/view/tlc_edge_drop.tal",
    "tests/self/view/tlc_edge_drop_swapped.tal",
    "tests/self/view/kept_order.tal",
    "tests/fixtures/constraints/view.tal",
    "examples/public/ports/FiniteMonotonic/mc_distributed_replicated_log.tal",
];

fn load(file: &str) -> (Checked, backend::Compilation) {
    let entry = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(file);
    let provider = modules::DiskProvider::new(&entry).unwrap();
    let project = modules::load(&provider, provider.entry()).unwrap();
    let checked = check::check_with_names(project.declarations, project.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    (checked, compilation)
}

fn check_trace(explorer: &Explorer<'_>, job: &JobReport, trace: &Trace) -> usize {
    let states = trace::replay_changes(trace).unwrap_or_else(|error| {
        panic!(
            "{} {}: the changes do not replay: {error}",
            job.spec, job.property
        )
    });
    let states: Vec<_> = states
        .iter()
        .map(|values| {
            explorer
                .state_from_trace_values(values)
                .expect("a model state")
        })
        .collect();
    let mut kept = 0;
    for (index, step) in trace.steps.iter().enumerate().skip(1) {
        let (before, after) = (&states[index - 1], &states[index]);
        let place = format!(
            "{} {} step {index} {}",
            job.spec, job.property, step.action.name
        );
        if step.action.name.starts_with(VIEW_STEP) {
            kept += 1;
            assert!(
                explorer
                    .same_view(&job.spec, &job.scenario, before, after)
                    .unwrap(),
                "{place}: not one view value"
            );
        } else if step.action.name == "stutter" {
            assert_eq!(before, after, "{place}");
        } else {
            let real = explorer
                .successors(&job.scenario, before)
                .unwrap()
                .into_iter()
                .any(|transition| {
                    transition.action_name(explorer) == step.action.name
                        && transition.successor == *after
                });
            assert!(real, "{place}: not a step of the model");
        }
    }
    match trace.end {
        Some(TraceEnd::Loop { step }) => {
            assert_eq!(
                states.last(),
                states.get(step),
                "{}: open loop",
                job.property
            )
        }
        Some(TraceEnd::Stuttering { .. }) | None => {}
    }
    if kept > 0 {
        assert!(
            job.diagnosis
                .as_ref()
                .is_some_and(|diagnosis| diagnosis.kind.starts_with("view_step:")),
            "{} {}: {:?}",
            job.spec,
            job.property,
            job.diagnosis
        );
    }
    kept
}

#[test]
fn a_lasso_under_a_view_replays_real_states() {
    let (mut lassos, mut steps, mut marked) = (0, 0, 0);
    let mut kept_steps = BTreeMap::new();
    for file in MODELS {
        let (checked, compilation) = load(file);
        let report = crate::explore::check_with_options(
            &compilation.source,
            &checked,
            &compilation.artifacts.jobs,
            &crate::explore::Options {
                skip_view_probe: true,
                ..Default::default()
            },
            true,
        );
        let arena = ValueArena::default();
        let explorer = Explorer::new(&compilation.source, &checked, &arena);
        for job in &report.jobs {
            let Some(trace) = job.trace.as_ref().filter(|trace| trace.end.is_some()) else {
                continue;
            };
            let kept = check_trace(&explorer, job, trace);
            lassos += 1;
            steps += trace.steps.len();
            marked += kept;
            kept_steps.insert(format!("{file} {} {}", job.spec, job.property), kept);
        }
    }
    eprintln!("view lassos: {lassos} traces, {steps} steps, {marked} kept-by-view steps");
    eprintln!("{kept_steps:#?}");
    assert_eq!(
        kept_steps["tests/self/view/tlc_edge_drop.tal with_view takes_back_a"],
        0
    );
    assert!(kept_steps["tests/self/view/tlc_atom_place.tal with_cap reaches_three"] > 0);
    assert_eq!(
        kept_steps["tests/self/view/trace_steps.tal with_view avoid_two"],
        0
    );
    assert!(lassos >= 8, "{lassos}");
}
