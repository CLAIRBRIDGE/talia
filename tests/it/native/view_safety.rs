use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    time::Duration,
};
use talia::{backend, budget, check, explore, modules, trace};

mod gaps;
mod gate;
mod no_view;
mod refines;
mod tool_tlc;
mod witness;

pub(super) const REPOSITORY_VIEWS: [(&str, &str, bool); 15] = [
    (
        "examples/public/ports/FiniteMonotonic/mc_distributed_replicated_log.tal",
        "main",
        false,
    ),
    (
        "examples/public/ports/NanoBlockchain/model.tal",
        "main",
        false,
    ),
    (
        "examples/public/ports/ewd998/mc_ewd998_chan_id.tal",
        "main",
        false,
    ),
    ("tests/fixtures/constraints/combined.tal", "main", false),
    (
        "tests/fixtures/constraints/instance-clauses/model.tal",
        "main",
        true,
    ),
    ("tests/fixtures/constraints/view.tal", "main", false),
    (
        "tests/fixtures/liveness/refine-view/refine_view.tal",
        "with_view",
        false,
    ),
    (
        "tests/fixtures/liveness/view-step-successor.tal",
        "main",
        false,
    ),
    ("tests/fixtures/meaning/view_hidden.tal", "main", false),
    ("tests/fixtures/meaning/view_hidden_step.tal", "main", false),
    ("tests/fixtures/meaning/view_multi.tal", "main", false),
    (
        "tests/tlc-regression/test-model/Github1487/model.tal",
        "regression_spec",
        true,
    ),
    (
        "tests/tlc-regression/test-model/LazySetPredDiskStateQueue/model.tal",
        "regression_spec",
        true,
    ),
    (
        "tests/tlc-regression/test-model/LazySetPredDiskStateQueue__b/model.tal",
        "regression_spec",
        true,
    ),
    (
        "tests/tlc-regression/test-model/LazyValueDiskStateQueue/model.tal",
        "regression_spec",
        true,
    ),
];

const OWN_SAFE: [(&str, &str); 2] = [
    ("tests/fixtures/view-safety/hidden_write.tal", "with_view"),
    ("tests/fixtures/view-safety/hidden_seed.tal", "with_view"),
];

const UNSAFE: [(&str, &str); 14] = [
    ("tests/self/view/merge_count.tal", "with_parity"),
    ("tests/self/view/merge_count.tal", "with_cap"),
    ("tests/self/view/c2_miss.tal", "with_parity"),
    ("tests/self/view/c2_miss.tal", "with_cap"),
    ("tests/self/view/tlc_atom_place.tal", "with_cap"),
    ("tests/self/view/kept_order.tal", "main"),
    ("tests/self/view/order_c2_miss.tal", "main"),
    ("tests/self/view/kept_race_slow.tal", "main"),
    ("tests/self/view/fair_enabled.tal", "with_view"),
    ("tests/fixtures/meaning/view_multi.tal", "main"),
    ("tests/fixtures/constraints/view.tal", "main"),
    ("tests/self/view/refine_view.tal", "with_view"),
    (
        "tests/fixtures/liveness/refine-view/refine_view.tal",
        "with_view",
    ),
    ("tests/self/view/kept_race.tal", "main"),
];

pub(super) fn load(file: &str, replacement: Option<&str>) -> Result<check::Checked, String> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(file);
    let folder = path.parent().unwrap();
    let entry = path.file_name().unwrap().to_string_lossy().into_owned();
    let mut files = BTreeMap::new();
    for item in fs::read_dir(folder).unwrap() {
        let item = item.unwrap().path();
        if item.extension().is_some_and(|extension| extension == "tal") {
            let name = item.file_name().unwrap().to_string_lossy().into_owned();
            files.insert(name, fs::read_to_string(&item).unwrap());
        }
    }
    if let Some(text) = replacement {
        files.insert(entry.clone(), text.to_string());
    }
    let provider = modules::FileMapProvider::new(files).map_err(|error| error.to_string())?;
    let project = modules::load(&provider, &entry).map_err(|error| error.to_string())?;
    check::check_with_names(project.declarations, project.names).map_err(|error| error.to_string())
}

pub(super) fn spec_view(checked: &check::Checked, spec: &str) -> check::SpecView {
    check::view_safety(checked)
        .into_iter()
        .find(|view| checked.names.short(&view.spec) == spec)
        .unwrap_or_else(|| panic!("spec {spec} has no view"))
}

fn run(checked: &check::Checked, spec: &str) -> trace::Report {
    let compilation = backend::compile(checked, "Model").unwrap();
    let jobs = compilation
        .artifacts
        .jobs
        .iter()
        .filter(|job| checked.names.short(&job.spec) == spec)
        .cloned()
        .collect::<Vec<_>>();
    assert!(!jobs.is_empty(), "spec {spec} has no jobs");
    explore::check_with_options(
        &compilation.source,
        checked,
        &jobs,
        &explore::Options {
            graph: true,
            workers: 1,
            timeout: Some(Duration::from_secs(120)),
            ..Default::default()
        },
        true,
    )
}

pub(super) fn without_view(text: &str, view: &str) -> String {
    let clause = format!("view {view}");
    let mut found = 0;
    let lines = text
        .lines()
        .map(|line| {
            let code = line.trim_start();
            if code.starts_with('#') {
                return line.to_string();
            }
            let mut out = line.to_string();
            while let Some(at) = out.find(&clause) {
                let before = out[..at].chars().last();
                let after = out[at + clause.len()..].chars().next();
                let word = |c: Option<char>| {
                    c.is_some_and(|c| c.is_alphanumeric() || c == '_' || c == '.')
                };
                if word(before) || word(after) {
                    break;
                }
                out.replace_range(at..at + clause.len(), "");
                found += 1;
            }
            out
        })
        .collect::<Vec<_>>();
    assert!(found > 0, "no `{clause}` clause");
    lines.join("\n") + "\n"
}

fn verdicts(report: &trace::Report) -> BTreeMap<(String, String), String> {
    report
        .jobs
        .iter()
        .map(|job| {
            (
                (job.scenario.clone(), job.property.clone()),
                job.actual.name().to_string(),
            )
        })
        .collect()
}

fn projections(graph: &budget::Graph, shown: &BTreeSet<String>) -> BTreeSet<String> {
    let paths = graph
        .paths
        .iter()
        .enumerate()
        .filter(|(_, path)| shown.contains(&graph.variables[path.variable]))
        .collect::<Vec<_>>();
    graph
        .states
        .iter()
        .map(|state| {
            paths
                .iter()
                .map(|(index, path)| {
                    let value = state[*index].map(|value| &graph.values[*index][value as usize]);
                    format!(
                        "{}={}",
                        serde_json::to_string(path).unwrap(),
                        serde_json::to_string(&value).unwrap()
                    )
                })
                .collect::<Vec<_>>()
                .join(";")
        })
        .collect()
}

fn shown_names(
    checked: &check::Checked,
    view: &check::SpecView,
    graph: &budget::Graph,
) -> BTreeSet<String> {
    let check::ViewSafety::ProvedSafe { shown } = &view.safety else {
        panic!("not proved safe");
    };
    shown
        .iter()
        .map(|name| {
            [
                name.as_str(),
                checked.names.display(name),
                checked.names.qualified(name),
            ]
            .into_iter()
            .find(|candidate| graph.variables.iter().any(|variable| variable == candidate))
            .unwrap_or_else(|| panic!("{name} is not a variable of {:?}", graph.variables))
            .to_string()
        })
        .collect()
}

fn compare_with_model(file: &str, spec: &str, text: &str) -> Result<(usize, usize), String> {
    let checked = load(file, Some(text)).unwrap();
    let view = spec_view(&checked, spec);
    let view_name = checked.names.display(&view.view).to_string();
    let with = run(&checked, spec);
    let model = load(file, Some(&without_view(text, &view_name))).unwrap();
    let without = run(&model, spec);
    let (kept, full) = match (&with.graph, &without.graph) {
        (Some(kept), Some(full)) => (kept, full),
        _ => return Err(format!("{file} {spec}: a graph is missing")),
    };
    if verdicts(&with) != verdicts(&without) {
        return Err(format!(
            "{file} {spec}: verdicts differ\n  with view:    {:?}\n  without view: {:?}",
            verdicts(&with),
            verdicts(&without)
        ));
    }
    let shown = shown_names(&checked, &view, full);
    let kept_values = projections(kept, &shown);
    let full_values = projections(full, &shown);
    if kept_values != full_values || kept_values.len() != kept.states.len() {
        return Err(format!(
            "{file} {spec}: {} kept states, {} kept view values, {} view values in the full graph",
            kept.states.len(),
            kept_values.len(),
            full_values.len()
        ));
    }
    Ok((with.jobs.len(), full.states.len()))
}

fn source(file: &str) -> String {
    fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join(file)).unwrap()
}

#[test]
fn view_rule_classifies_every_repository_view() {
    let mut proved = 0;
    for (file, spec, expected) in REPOSITORY_VIEWS {
        let checked = load(file, None).unwrap_or_else(|error| panic!("{file}: {error}"));
        let view = spec_view(&checked, spec);
        println!(
            "rule: {file} spec {spec}: {}",
            match view.first_reason() {
                None => "proved safe".to_string(),
                Some(reason) => format!("unknown: {} (line {})", reason.text, reason.span.line),
            }
        );
        assert_eq!(view.proved_safe(), expected, "{file} spec {spec}: {view:?}");
        proved += usize::from(expected);
    }
    for (file, spec) in OWN_SAFE {
        let checked = load(file, None).unwrap();
        let view = spec_view(&checked, spec);
        assert!(view.proved_safe(), "{file}: {view:?}");
    }
    println!(
        "rule: {proved} of {} repository views proved safe",
        REPOSITORY_VIEWS.len()
    );
}

#[test]
fn proved_safe_views_keep_the_verdicts_of_the_model() {
    let models = REPOSITORY_VIEWS
        .iter()
        .filter(|(_, _, safe)| *safe)
        .map(|(file, spec, _)| (*file, *spec))
        .chain(OWN_SAFE);
    let (mut count, mut jobs, mut states) = (0, 0, 0);
    for (file, spec) in models {
        let (compared, full) =
            compare_with_model(file, spec, &source(file)).unwrap_or_else(|error| panic!("{error}"));
        println!(
            "(a) {file} spec {spec}: {compared} jobs equal, {full} states of the full graph mapped"
        );
        count += 1;
        jobs += compared;
        states += full;
    }
    println!("(a) {count} models, {jobs} jobs with equal verdicts, {states} states mapped");
    assert_eq!(count, 7);
}

#[test]
fn view_rule_proves_no_unsafe_model_safe_and_witnesses_are_real() {
    let mut witnesses = 0;
    for (file, spec) in UNSAFE {
        let checked = load(file, None).unwrap_or_else(|error| panic!("{file}: {error}"));
        let view = spec_view(&checked, spec);
        assert!(
            !view.proved_safe(),
            "FAULT OF THE RULE: {file} spec {spec} is unsafe: {view:?}"
        );
        let report = run(&checked, spec);
        let Some(witness) = report
            .jobs
            .iter()
            .find_map(|job| job.view.as_ref().and_then(|mark| mark.witness.clone()))
        else {
            println!("(b) {file} spec {spec}: not proved safe; no witness");
            continue;
        };
        assert_ne!(witness.kept_value, witness.dropped_value, "{witness:?}");
        let view_name = checked.names.display(&view.view).to_string();
        let model = load(file, Some(&without_view(&source(file), &view_name))).unwrap();
        let full = run(&model, spec);
        let reachable = state_texts(full.graph.as_ref().expect("full graph"))
            .iter()
            .map(|state| sorted_parts(state))
            .collect::<BTreeSet<_>>();
        for state in [&witness.kept, &witness.dropped] {
            assert!(
                reachable.contains(&sorted_parts(state)),
                "{file} spec {spec}: witness state {state} is not reachable: {reachable:?}"
            );
        }
        println!(
            "(b) {file} spec {spec}: witness on {}: kept {} ({}), dropped {} ({})",
            witness.observation,
            witness.kept,
            witness.kept_value,
            witness.dropped,
            witness.dropped_value
        );
        witnesses += 1;
    }
    println!(
        "(b) {} unsafe models, none proved safe, {witnesses} real witnesses",
        UNSAFE.len()
    );
}

fn sorted_parts(state: &str) -> String {
    let mut parts = state.split(", ").collect::<Vec<_>>();
    parts.sort_unstable();
    parts.join(", ")
}

fn state_texts(graph: &budget::Graph) -> BTreeSet<String> {
    assert!(
        graph.paths.iter().all(|path| path.steps.is_empty()),
        "the witness check reads graphs of scalar variables only"
    );
    graph
        .states
        .iter()
        .map(|state| {
            graph
                .paths
                .iter()
                .enumerate()
                .map(|(index, path)| {
                    let value = &graph.values[index][state[index].unwrap() as usize];
                    format!("{} = {}", graph.variables[path.variable], value.human())
                })
                .collect::<Vec<_>>()
                .join(", ")
        })
        .collect()
}

fn mutants(text: &str, view: &str) -> Vec<(String, String)> {
    let head = format!("derived {view} = (");
    let Some(start) = text.find(&head) else {
        return vec![];
    };
    let open = start + head.len();
    let close = open + text[open..].find(')').unwrap();
    let parts = text[open..close]
        .split(',')
        .map(str::trim)
        .collect::<Vec<_>>();
    if parts.len() < 2 {
        return vec![];
    }
    (0..parts.len())
        .map(|dropped| {
            let rest = parts
                .iter()
                .enumerate()
                .filter(|(index, _)| *index != dropped)
                .map(|(_, part)| *part)
                .collect::<Vec<_>>();
            let value = if rest.len() == 1 {
                rest[0].to_string()
            } else {
                format!("({})", rest.join(", "))
            };
            let mutant = format!(
                "{}{value}{}",
                &text[..start + head.len() - 1],
                &text[close + 1..]
            );
            (parts[dropped].to_string(), mutant)
        })
        .collect()
}

#[test]
fn view_mutants_that_change_a_verdict_are_not_proved_safe() {
    let models = REPOSITORY_VIEWS
        .iter()
        .filter(|(_, _, safe)| *safe)
        .map(|(file, spec, _)| (*file, *spec))
        .chain(OWN_SAFE);
    let (mut total, mut no_mutant, mut proved, mut changed, mut refused_changed) = (0, 0, 0, 0, 0);
    for (file, spec) in models {
        let text = source(file);
        let checked = load(file, None).unwrap();
        let view = checked
            .names
            .display(&spec_view(&checked, spec).view)
            .to_string();
        let mutants = mutants(&text, &view);
        if mutants.is_empty() {
            println!("(c) {file}: the view has one part; no mutant");
            no_mutant += 1;
        }
        for (dropped, mutant) in mutants {
            total += 1;
            let checked = load(file, Some(&mutant))
                .unwrap_or_else(|error| panic!("{file} without {dropped}: {error}"));
            let safe = spec_view(&checked, spec).proved_safe();
            let with = verdicts(&run(&checked, spec));
            let model = load(file, Some(&without_view(&mutant, &view))).unwrap();
            let without = verdicts(&run(&model, spec));
            let differs = with != without;
            println!(
                "(c) {file} without {dropped}: {}, verdicts {}",
                if safe {
                    "proved safe"
                } else {
                    "not proved safe"
                },
                if differs { "CHANGE" } else { "equal" }
            );
            assert!(
                !(safe && differs),
                "FAULT OF THE RULE: {file} without {dropped} is proved safe and changes a verdict\n  with view:    {with:?}\n  without view: {without:?}"
            );
            if safe {
                proved += 1;
                compare_with_model(file, spec, &mutant).unwrap_or_else(|error| panic!("{error}"));
            }
            changed += usize::from(differs);
            refused_changed += usize::from(differs && !safe);
        }
    }
    println!(
        "(c) {total} mutants ({no_mutant} models with no mutant): {proved} proved safe with equal verdicts and view values, {changed} change a verdict, {refused_changed} of those not proved safe"
    );
    assert_eq!(changed, refused_changed);
    assert!(
        changed > 0,
        "no mutant changes a verdict: the test has no force"
    );
}
