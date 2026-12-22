use super::*;

#[derive(Debug, Default)]
pub(super) struct DeltaCounts {
    pub(super) traces: usize,
    pub(super) steps: usize,
    pub(super) changes: usize,
    pub(super) keyed: usize,
    pub(super) removals: usize,
    pub(super) stutters: usize,
    pub(super) other_action: usize,
    pub(super) view_steps: usize,
}

pub(super) fn compile_entry(path: &str) -> Result<(Checked, backend::Compilation), String> {
    let entry = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(path);
    let provider = modules::DiskProvider::new(&entry)?;
    let project = modules::load(&provider, provider.entry()).map_err(|error| error.to_string())?;
    let checked = check::check_with_names(project.declarations, project.names)
        .map_err(|error| error.to_string())?;
    let compilation = backend::compile(&checked, "Model").map_err(|error| error.to_string())?;
    Ok((checked, compilation))
}

fn wire(changes: &[Change]) -> Vec<(String, Option<Value>, Value)> {
    changes
        .iter()
        .map(|change| {
            (
                change.path.clone(),
                change.before.clone(),
                change.after.clone(),
            )
        })
        .collect()
}

pub(super) fn is_removal(change: &Change) -> bool {
    let (Some(Value::Map(before)), Value::Map(after)) = (&change.before, &change.after) else {
        return false;
    };
    before
        .iter()
        .any(|(key, _)| after.iter().all(|(candidate, _)| candidate != key))
}

pub(super) fn check_diff<'a>(
    explorer: &explore::Explorer<'a>,
    before: Option<&explore::State<'a>>,
    after: &explore::State<'a>,
    reported: &[Change],
) -> Result<(), String> {
    let native = explore::state_changes(explorer, before, after);
    if wire(&native) != wire(reported) {
        return Err(format!(
            "reported {:?}\nnative diff {:?}",
            wire(reported),
            wire(&native)
        ));
    }
    let values = |state| {
        explorer
            .state_values(state)
            .into_iter()
            .collect::<BTreeMap<_, _>>()
    };
    let previous = before.map(values).unwrap_or_default();
    let mut decoded = wire(&state_changes(&previous, &values(after), before.is_none()));
    let mut native = wire(&native);
    decoded.sort();
    native.sort();
    if decoded != native {
        return Err(format!(
            "TLC decoder diff {decoded:?}\nnative diff {native:?}"
        ));
    }
    Ok(())
}

pub(super) fn check_trace_deltas(
    model: &core::Model,
    checked: &Checked,
    scenario: &str,
    spec: &str,
    trace: &Trace,
    counts: &mut DeltaCounts,
) -> Result<(), String> {
    let states = replay_changes(trace)?;
    let arena = explore::ValueArena::default();
    let explorer = explore::Explorer::new(model, checked, &arena);
    let native = states
        .iter()
        .enumerate()
        .map(|(index, values)| {
            explorer
                .state_from_trace_values(values)
                .ok_or_else(|| format!("step {index}: the rebuilt state is not a model state"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    check_diff(&explorer, None, &native[0], &trace.steps[0].changes)
        .map_err(|error| format!("step 0: {error}"))?;
    for index in 1..native.len() {
        let (before, after, step) = (&native[index - 1], &native[index], &trace.steps[index]);
        let successors = explorer
            .successors(scenario, before)
            .map_err(|error| error.message)?;
        let actions = successors
            .iter()
            .filter(|transition| &transition.successor == after)
            .map(|transition| transition.action_name(&explorer))
            .collect::<Vec<_>>();
        if actions.is_empty() {
            if before == after {
                counts.stutters += 1;
            } else if successors.iter().any(|transition| {
                matches!(
                    explorer.same_view(spec, scenario, &transition.successor, after),
                    Ok(true)
                )
            }) {
                counts.view_steps += 1;
            } else {
                return Err(format!(
                    "step {index} ({}): the rebuilt state is not a successor",
                    step.action.name
                ));
            }
        } else if !actions.contains(&step.action.name.as_str()) {
            counts.other_action += 1;
        }
        check_diff(&explorer, Some(before), after, &step.changes)
            .map_err(|error| format!("step {index} ({}): {error}", step.action.name))?;
    }
    counts.traces += 1;
    counts.steps += trace.steps.len();
    for step in trace.steps.iter().skip(1) {
        counts.changes += step.changes.len();
        counts.keyed += step
            .changes
            .iter()
            .filter(|change| change.path.contains('['))
            .count();
        counts.removals += step
            .changes
            .iter()
            .filter(|change| is_removal(change))
            .count();
    }
    Ok(())
}

pub(super) const TYPES_FIXTURE: &str = "tests/fixtures/trace-deltas-types.tal";

fn displayed_paths(trace: &Trace) -> Vec<Vec<String>> {
    trace
        .steps
        .iter()
        .skip(1)
        .map(|step| {
            let mut paths = step
                .changes
                .iter()
                .map(|change| change.path.clone())
                .collect::<Vec<_>>();
            paths.sort();
            paths
        })
        .collect()
}

fn paths(paths: &[&str]) -> Vec<String> {
    let mut paths = paths
        .iter()
        .map(|path| (*path).to_string())
        .collect::<Vec<_>>();
    paths.sort();
    paths
}

#[test]
fn native_deltas_of_every_value_type_rebuild_each_state() {
    let (checked, compilation) = compile_entry(TYPES_FIXTURE).unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let job = report
        .jobs
        .iter()
        .find(|job| job.property == "short")
        .unwrap();
    assert_eq!(job.actual, Actual::Counterexample, "{:?}", job.error);
    let trace = job.trace.as_ref().unwrap();
    let mut counts = DeltaCounts::default();
    check_trace_deltas(
        &compilation.source,
        &checked,
        &job.scenario,
        &job.spec,
        trace,
        &mut counts,
    )
    .unwrap();
    assert_eq!((counts.steps, counts.removals, counts.stutters), (9, 4, 0));
    let shown = display_job(job.clone(), &report.names);
    let shown = shown.trace.as_ref().unwrap();
    replay_changes(shown).unwrap();
    let expected = vec![
        paths(&["pc", "ints[-1]", "ints[3]"]),
        paths(&["pc", "ints"]),
        paths(&[
            "pc",
            r#"strs["a]b"]"#,
            r#"strs["q\"x"]"#,
            r#"strs["line\nnext"]"#,
            r#"strs["back\\slash"]"#,
            r#"strs["[x"]"#,
            r#"plain["a"]"#,
        ]),
        paths(&["pc", "strs"]),
        paths(&[
            "pc",
            r#"recs[Msg(to: 1, body: "x]")]"#,
            r#"recs[Msg(to: 2, body: "q\"[")]"#,
            "sets[{1, 2}]",
            "sets[{}]",
            "sets[{3}]",
            "tups[(Waiting, -1)]",
            "tups[(Done, 2)]",
            "lists[[1, 2]]",
            "lists[[]]",
            "maps[{1: True}]",
            "maps[{:}]",
            "bools[True]",
            "bools[False]",
            "opts[Some(1)]",
            "opts[None]",
            "enums[Waiting]",
            "enums[Done]",
            "variants[Put(v: 1)]",
            "variants[Drop]",
        ]),
        paths(&["pc", "nested[1]"]),
        paths(&[
            "pc", "flags", "queue", "rec", "opt", "kinds[0]", "kinds[1]", "picked",
        ]),
        paths(&["pc", "recs"]),
    ];
    assert_eq!(displayed_paths(shown), expected);
    let removal = &shown.steps[2].changes[1];
    assert_eq!(
        serde_json::to_string(removal).unwrap(),
        r#"{"path":"ints","before":{"map":[{"key":-1,"value":5},{"key":2,"value":0},{"key":3,"value":1}]},"after":{"map":[{"key":-1,"value":5},{"key":3,"value":1}]}}"#
    );
    let inner = &shown.steps[6].changes[1];
    assert_eq!(inner.path, "nested[1]");
    assert_eq!(inner.after.human(), "{1: 0}");
    let option = shown.steps[7]
        .changes
        .iter()
        .find(|change| change.path == "opt");
    assert_eq!(
        option.map(|change| (
            change.before.as_ref().unwrap().human(),
            change.after.human()
        )),
        Some(("Some(1)".into(), "None".into()))
    );
    let human = report.human();
    assert!(human.contains(r#"strs["line\nnext"]: 0 → 3"#), "{human}");
}

const MODULE_LIB: &str = "pub type Phase {\n  Waiting\n  Done\n}\n\npub type Note {\n  Note(to: Int, phase: Phase)\n}\n\npub state seen: Map(Phase, Int)\npub state notes: Map(Note, Int)\npub state picks: Map(Option(Phase), Int)\n\ninit {\n  seen = {Waiting: 0}\n  notes = {Note(to: 1, phase: Waiting): 0}\n  picks = {None: 0}\n}\n\npub update mark(n: Int) {\n  seen' = {..seen, Waiting: n, Done: n}\n  notes' = {..notes, Note(to: 2, phase: Done): n}\n  picks' = {..picks, Some(Done): n}\n}\n\npub update forget(n: Int) {\n  seen' = {k in map.keys(seen) - {Waiting} |-> seen[k] + n}\n}\n";

const MODULE_MAIN: &str = "use lib\n\ninst a = lib()\ninst b = lib()\n\nstate pc: Int\n\ninit { pc = 0 }\n\naction first {\n  require pc == 0\n  next {\n    pc' = 1\n    mark(a, 1)\n  }\n}\n\naction second {\n  require pc == 1\n  next {\n    pc' = 2\n    forget(a, 0)\n    mark(b, 2)\n  }\n}\n\nstep {\n  choose {\n    first\n    second\n  }\n}\n\ninvariant short { pc < 2 }\n\nspec main {\n  expect Counterexample for short\n}\n";

#[test]
fn a_step_in_a_model_with_modules_is_translated_whole() {
    let provider = modules::FileMapProvider::new(BTreeMap::from([
        ("lib.tal".to_string(), MODULE_LIB.to_string()),
        ("model.tal".to_string(), MODULE_MAIN.to_string()),
    ]))
    .unwrap();
    let project = modules::load(&provider, "model.tal").unwrap();
    let checked = check::check_with_names(project.declarations, project.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    let job = report
        .jobs
        .iter()
        .find(|job| job.property == "short")
        .unwrap();
    let trace = job.trace.as_ref().unwrap();
    let mut counts = DeltaCounts::default();
    check_trace_deltas(
        &compilation.source,
        &checked,
        &job.scenario,
        &job.spec,
        trace,
        &mut counts,
    )
    .unwrap();
    let mut step = trace.steps[2].clone();
    translate_step(&mut step, &report.names);
    let shown = display_job(job.clone(), &report.names);
    let shown = shown.job.trace.unwrap();
    assert_eq!(step, shown.steps[2]);
    replay_changes(&shown).unwrap();
    let text = shown
        .steps
        .iter()
        .flat_map(|step| &step.changes)
        .map(|change| {
            let before = change.before.as_ref().map(Value::human).unwrap_or_default();
            format!("{}: {before} -> {}\n", change.path, change.after.human())
        })
        .collect::<String>();
    assert!(!text.contains("__"), "a generated name is shown:\n{text}");
    let picks = shown.steps[1]
        .changes
        .iter()
        .find(|change| change.path.ends_with("[Some(Done)]") || change.path.contains("Some("))
        .unwrap_or_else(|| panic!("no option key: {text}"));
    let (_, keys) = split_path(&picks.path).unwrap();
    let key = parse_key(keys[0]).unwrap();
    assert_eq!(key.human(), keys[0]);
    assert!(keys[0].starts_with("Some("), "{}", picks.path);
    assert_eq!(counts.removals, 1);
}

#[test]
fn a_tlc_option_value_keeps_its_payload() {
    let source = "state opt: Option(Int)\ninit { opt = Some(1) }\nstep { next {} }\nspec main {}\n";
    let checked = check::check(parser::parse("option.tal", source).unwrap()).unwrap();
    let build = backend::emit(&checked, "Model").unwrap();
    let decoder = Decoder::new(&build, &checked);
    let tag = checked
        .records
        .values()
        .flat_map(|record| record.constructors.keys())
        .find(|name| checked.names.display(name) == "Some")
        .unwrap();
    let mut value = decoder.state_value("v_opt", &format!("[tag |-> \"{tag}\", value |-> 1]"));
    translate_value(&mut value, &checked.names);
    assert_eq!(value.human(), "Some(1)");
}
