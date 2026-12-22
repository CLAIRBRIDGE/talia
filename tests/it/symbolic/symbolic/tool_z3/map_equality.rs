use super::*;
use serde_json::Value;
use std::collections::BTreeMap;
use std::process::Command;

const ROOT: &str = "tests/fixtures/symbolic/map_equality_";
const REFINEMENT: &str = "tests/fixtures/refinement/map_equality";

fn run(path: &str, arguments: &[&str]) -> Value {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", path, "--json", "--timeout", "120"])
        .args(arguments)
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{path}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn verdicts(report: &Value) -> Vec<(String, String)> {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| {
            let actual = job["actual"].as_str().unwrap();
            let actual = if actual == "BoundedHolds" {
                "Holds"
            } else {
                actual
            };
            (
                job["property"].as_str().unwrap().to_owned(),
                actual.to_owned(),
            )
        })
        .collect()
}

fn assert_replayed(report: &Value) {
    for job in report["jobs"].as_array().unwrap() {
        if matches!(
            job["actual"].as_str(),
            Some("Counterexample" | "NotInductive")
        ) {
            assert_eq!(job["replay"]["checked"], true, "{job:#}");
            assert!(job["replay"]["fault"].is_null(), "{job:#}");
        }
    }
}

#[test]
fn map_equality_verdicts_agree_with_the_native_engine_and_replay() {
    let test = "map_equality_verdicts_agree_with_the_native_engine_and_replay";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    let expected_failures = [
        (
            "flat",
            vec!["never_guarded", "flags_stay_empty", "never_diverged"],
        ),
        ("nested", vec!["never_widened"]),
        ("int_keys", vec!["never_differ"]),
        ("keys", vec!["never_two", "cells_wrong"]),
        ("tuple_nest", vec!["bound_fails", "nested_fails", "alw_bad"]),
        ("seven_key", vec!["bound_fails", "nested_fails", "alw_bad"]),
        (
            "tuple_nest8",
            vec!["bound_fails", "nested_fails", "alw_bad"],
        ),
        ("refinement/holds", vec![]),
        ("refinement/fails", vec!["target"]),
    ];
    for (fixture, failures) in expected_failures {
        let path = if let Some(name) = fixture.strip_prefix("refinement/") {
            format!("{REFINEMENT}/{name}.tal")
        } else {
            format!("{ROOT}{fixture}.tal")
        };
        let native = run(&path, &["--engine", "native", "--length", "4"]);
        let symbolic = run(&path, &["--engine", "symbolic", "--length", "4"]);
        assert_eq!(verdicts(&symbolic), verdicts(&native), "{symbolic:#}");
        for (property, actual) in verdicts(&native) {
            let expected = if failures.contains(&property.as_str()) {
                "Counterexample"
            } else {
                "Holds"
            };
            assert_eq!(actual, expected, "{fixture} {property}: {native:#}");
        }
        assert_replayed(&symbolic);
    }
}

#[test]
fn inductive_map_equality_proves_or_gives_a_replayed_cti() {
    let test = "inductive_map_equality_proves_or_gives_a_replayed_cti";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    for (fixture, property, expected) in [
        ("flat", "agree_before_three", "InductiveHolds"),
        ("flat", "differ_at_three", "NotInductive"),
        ("flat", "never_diverged", "NotInductive"),
        ("nested", "same_before_two", "InductiveHolds"),
        ("nested", "never_widened", "NotInductive"),
        ("int_keys", "agree_before_two", "InductiveHolds"),
    ] {
        let path = format!("{ROOT}{fixture}.tal");
        let report = run(&path, &["--engine", "symbolic", "--inductive", property]);
        let job = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == property)
            .unwrap();
        assert_eq!(job["actual"], expected, "{fixture} {property}: {job:#}");
        assert_replayed(&report);
    }
}

fn saved_smt(path: &str, directory: &std::path::Path) -> String {
    saved_smt_at(path, directory, "1")
}

fn saved_smt_at(path: &str, directory: &std::path::Path, length: &str) -> String {
    let report = run(
        path,
        &[
            "--engine",
            "symbolic",
            "--length",
            length,
            "--save-smt",
            directory.to_str().unwrap(),
        ],
    );
    assert!(report["jobs"].as_array().is_some(), "{report:#}");
    files_text(directory)
}

fn files_text(directory: &std::path::Path) -> String {
    let mut text = String::new();
    for entry in std::fs::read_dir(directory).unwrap() {
        let entry = entry.unwrap().path();
        if entry.is_dir() {
            text += &files_text(&entry);
        } else {
            text += &std::fs::read_to_string(entry).unwrap();
        }
    }
    text
}

fn map_eq_binders(text: &str) -> BTreeSet<String> {
    text.split("(forall ((map_eq_")
        .skip(1)
        .map(|rest| rest.split(' ').next().unwrap().to_owned())
        .collect()
}

fn temporary(name: &str) -> std::path::PathBuf {
    let path =
        std::env::temp_dir().join(format!("talia-map-equality-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&path);
    std::fs::create_dir_all(&path).unwrap();
    path
}

#[test]
fn finite_key_map_equality_is_written_out_within_the_budget() {
    let test = "finite_key_map_equality_is_written_out_within_the_budget";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    let root = temporary("text");
    let flat = saved_smt(&format!("{ROOT}flat.tal"), &root.join("flat"));
    assert!(flat.contains("(check-sat"));
    assert!(!flat.contains("map_eq_"), "flat keeps a quantifier");
    let nested = map_eq_binders(&saved_smt(
        &format!("{ROOT}nested.tal"),
        &root.join("nested"),
    ));
    assert!(
        nested.is_empty(),
        "a nest within 32 copies is written out: {nested:?}"
    );
    let int = map_eq_binders(&saved_smt(
        &format!("{ROOT}int_keys.tal"),
        &root.join("int"),
    ));
    let _ = std::fs::remove_dir_all(&root);
    assert!(
        int.iter().any(|b| b.starts_with("Map_I_")),
        "int keys keep the quantifier: {int:?}"
    );
}

fn enumeration(name: &str, count: usize) -> String {
    let members = (0..count)
        .map(|index| format!("  {name}{index}\n"))
        .collect::<String>();
    format!("type {name} {{\n{members}}}\n\n")
}

fn compared_model(enums: &[(&str, usize)], states: &[(&str, &str)]) -> String {
    let mut source = enums
        .iter()
        .map(|(name, count)| enumeration(name, *count))
        .collect::<String>();
    source += "type Pair {\n  Pair(x: Map(Three, Bool), y: Map(Four, 0..1))\n}\n\n";
    let mut init = String::new();
    let mut same = Vec::new();
    for (state, ty) in states {
        let name = state.split('[').next().unwrap();
        let copy = state.replacen(name, &format!("{name}2"), 1);
        source += &format!("state {state}: {ty}\nstate {copy}: {ty}\n");
        let (set, empty) = match (state.contains('['), *ty) {
            (true, _) => ("|->", "{:}"),
            (false, "Pair") => ("=", "Pair(x: {:}, y: {:})"),
            (false, ty) if ty.starts_with('(') => ("=", "({:}, {:})"),
            _ => ("=", "{:}"),
        };
        init += &format!("  {name} {set} {empty}\n  {name}2 {set} {empty}\n");
        same.push(format!("{name} == {name}2"));
    }
    source
        + &format!(
            "\ninit {{\n{init}}}\n\nstep {{ next {{}} }}\n\ninvariant same {{ {} }}\n\nspec main {{}}\n",
            same.join(" && ")
        )
}

#[test]
fn small_map_equalities_are_written_out_under_the_job_measure() {
    let test = "small_map_equalities_are_written_out_under_the_job_measure";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    let enums = [
        ("One", 1),
        ("Two", 2),
        ("Three", 3),
        ("Four", 4),
        ("Five", 5),
        ("Six", 6),
        ("Seven", 7),
    ];
    let cases: [(&str, &str, &str); 9] = [
        ("flat_seven", "a", "Map(Seven, 0..1)"),
        ("flat_tuple", "a", "Map((Bool, Seven), 0..1)"),
        ("nest_two_one", "a", "Map(Two, Map(One, 0..1))"),
        ("nest_six_five", "a", "Map(Six, Map(Five, 0..1))"),
        (
            "nest_seven_tuple",
            "a",
            "Map(Seven, Map((Bool, Four), 0..1))",
        ),
        ("tuple", "a", "(Map(Three, Bool), Map(Four, 0..1))"),
        ("record", "a", "Pair"),
        ("keys_three", "cells[0..2]", "Map(Three, Bool)"),
        ("tuple_key", "a", "Map((Bool, Bool), 0..1)"),
    ];
    let root = temporary("copies");
    for (name, state, ty) in cases {
        let model = root.join(format!("{name}.tal"));
        std::fs::write(&model, compared_model(&enums, &[(state, ty)])).unwrap();
        let binders = map_eq_binders(&saved_smt(model.to_str().unwrap(), &root.join(name)));
        assert!(binders.is_empty(), "{name}: {binders:?}");
    }
    let _ = std::fs::remove_dir_all(&root);
}

fn chained(members: usize, inserts: usize, offset: usize) -> String {
    (0..inserts).fold("{:}".to_owned(), |chain, index| {
        format!("map.insert({chain}, B{}, 1)", (index + offset) % members)
    })
}

fn chain_model(
    maps: usize,
    members: usize,
    inserts: usize,
    distinct: bool,
    unequal: bool,
) -> String {
    let chains = (0..maps)
        .map(|map| chained(members, inserts, if distinct { map } else { 0 }))
        .collect::<Vec<_>>();
    let mut source = enumeration("B", members);
    let mut init = String::new();
    let mut next = String::new();
    for (map, chain) in chains.iter().enumerate() {
        source += &format!("state a{map}: Map(B, 0..1)\n");
        init += &format!("  a{map} = {{:}}\n");
        next += &format!("    a{map}' = {chain}\n");
    }
    let same = |last: &str| {
        chains
            .iter()
            .enumerate()
            .map(|(map, chain)| {
                if map + 1 == maps {
                    format!("a{map} == {last}")
                } else {
                    format!("a{map} == {chain}")
                }
            })
            .collect::<Vec<_>>()
            .join(" && ")
    };
    source += &format!(
        "state t: 0..1\n\ninit {{\n{init}  t = 0\n}}\n\n\
         action go {{\n  require t == 0\n  next {{\n{next}    t' = 1\n  }}\n}}\n\n\
         step {{ go }}\n\ninvariant hold {{ t == 0 || ({}) }}\n\n",
        same(&chains[maps - 1])
    );
    if unequal {
        let changed = format!("map.insert({}, B0, 0)", chains[maps - 1]);
        source += &format!("invariant cex {{ t == 0 || ({}) }}\n\n", same(&changed));
    }
    source + "spec main { allow Deadlock }\n"
}

fn equality_forms(
    path: &str,
    length: &str,
    directory: &std::path::Path,
) -> BTreeMap<String, (String, u64)> {
    std::fs::create_dir_all(directory).unwrap();
    let log = directory.join("engine.jsonl");
    run(
        path,
        &[
            "--engine",
            "symbolic",
            "--length",
            length,
            "--engine-log",
            log.to_str().unwrap(),
        ],
    );
    let mut job = String::new();
    let mut forms = BTreeMap::new();
    for line in std::fs::read_to_string(&log).unwrap().lines() {
        let event: Value = serde_json::from_str(line).unwrap();
        match event["event"].as_str() {
            Some("symbolic_job") => job = event["property"].as_str().unwrap().to_owned(),
            Some("map_equality_budget") => {
                forms.insert(
                    job.clone(),
                    (
                        event["form"].as_str().unwrap_or("").to_owned(),
                        event["written_copies"].as_u64().unwrap(),
                    ),
                );
            }
            _ => {}
        }
    }
    forms
}

fn check_chains(test: &str, source: &str, written: bool, unequal: bool) {
    let root = temporary(test);
    let model = root.join("chains.tal");
    std::fs::write(&model, source).unwrap();
    let path = model.to_str().unwrap();
    let binders = map_eq_binders(&saved_smt_at(path, &root.join("smt"), "2"));
    let forms = equality_forms(path, "2", &root.join("log"));
    let native = run(path, &["--engine", "native", "--length", "2"]);
    let symbolic = run(path, &["--engine", "symbolic", "--length", "2"]);
    let _ = std::fs::remove_dir_all(&root);
    assert_eq!(binders.is_empty(), written, "{binders:?}");
    let (form, copies) = &forms["hold"];
    if written {
        assert_eq!(form, "all", "{forms:?}");
    } else {
        assert_eq!((form.as_str(), *copies), ("small", 0), "{forms:?}");
    }
    assert_eq!(verdicts(&symbolic), verdicts(&native), "{symbolic:#}");
    let mut expected = vec![("<structural>", "Holds"), ("hold", "Holds")];
    if unequal {
        expected.push(("cex", "Counterexample"));
    }
    let expected = expected
        .into_iter()
        .map(|(p, a)| (p.to_owned(), a.to_owned()))
        .collect::<Vec<_>>();
    assert_eq!(verdicts(&native), expected);
    assert_replayed(&symbolic);
}

#[test]
fn a_job_just_under_the_measure_writes_every_equality_out() {
    let test = "a_job_just_under_the_measure_writes_every_equality_out";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    check_chains(test, &chain_model(4, 64, 16, false, true), true, true);
}

#[test]
fn a_job_just_above_the_measure_keeps_the_small_form() {
    let test = "a_job_just_above_the_measure_keeps_the_small_form";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    check_chains(test, &chain_model(4, 64, 16, true, false), false, false);
}

#[test]
fn many_equalities_in_one_job_keep_the_small_form() {
    let test = "many_equalities_in_one_job_keep_the_small_form";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    for maps in [16, 64] {
        check_chains(test, &chain_model(maps, 64, 16, true, false), false, false);
    }
}

#[test]
fn the_eight_member_nest_keeps_the_small_form_in_its_temporal_jobs_only() {
    let test = "the_eight_member_nest_keeps_the_small_form_in_its_temporal_jobs_only";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    let root = temporary(test);
    let forms = equality_forms(&format!("{ROOT}tuple_nest8.tal"), "4", &root);
    let _ = std::fs::remove_dir_all(&root);
    for (job, form) in [
        ("alw_bad", "small"),
        ("alw_eq", "small"),
        ("nested_fails", "all"),
        ("bound_fails", "all"),
        ("bound_holds", "all"),
    ] {
        assert_eq!(
            forms.get(job).map(|(form, _)| form.as_str()),
            Some(form),
            "{job}: {forms:?}"
        );
    }
}

fn budget_events(path: &str, arguments: &[&str], log: &std::path::Path) -> Vec<(String, Value)> {
    let mut all = vec![
        "--engine",
        "symbolic",
        "--engine-log",
        log.to_str().unwrap(),
    ];
    all.extend_from_slice(arguments);
    run(path, &all);
    let mut kind = String::new();
    let mut events = Vec::new();
    for line in std::fs::read_to_string(log).unwrap().lines() {
        let event: Value = serde_json::from_str(line).unwrap();
        match event["event"].as_str() {
            Some("symbolic_job") => kind = event["kind"].as_str().unwrap_or("").to_owned(),
            Some("map_equality_budget") => events.push((kind.clone(), event)),
            _ => {}
        }
    }
    events
}

#[test]
fn no_job_kind_ends_above_its_map_equality_estimate() {
    let test = "no_job_kind_ends_above_its_map_equality_estimate";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    let root = temporary(test);
    let mut kinds = BTreeSet::new();
    for (model, length) in [("s75", "4"), ("s215", "4"), ("s290", "2")] {
        let path = format!("{ROOT}estimate/{model}/main.tal");
        let runs = [vec!["--length", length], vec!["--inductive", "eq_hold"]];
        for (index, arguments) in runs.iter().enumerate() {
            let log = root.join(format!("{model}-{index}.jsonl"));
            for (kind, event) in budget_events(&path, arguments, &log) {
                assert_eq!(event["estimate_exceeded"], false, "{model} {kind}: {event}");
                kinds.insert(if index == 1 {
                    format!("inductive {kind}")
                } else {
                    kind
                });
            }
        }
    }
    let _ = std::fs::remove_dir_all(&root);
    for kind in [
        "temporal",
        "refinement_fairness",
        "refinement",
        "invariant",
        "inductive invariant",
    ] {
        assert!(kinds.contains(kind), "{kind}: {kinds:?}");
    }
}

#[test]
fn a_tuple_range_key_job_above_the_measure_keeps_the_small_form() {
    let test = "a_tuple_range_key_job_above_the_measure_keeps_the_small_form";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    let chain = |offset: usize| {
        (0..16).fold("{:}".to_owned(), |chain, index| {
            format!(
                "map.insert({chain}, (True, {}), True)",
                (index + offset) % 32
            )
        })
    };
    let chains = (0..4).map(chain).collect::<Vec<_>>();
    let mut source = String::new();
    let (mut init, mut next, mut same) = (String::new(), String::new(), Vec::new());
    for (map, chain) in chains.iter().enumerate() {
        source += &format!("state a{map}: Map((Bool, 0..31), Bool)\n");
        init += &format!("  a{map} = {{:}}\n");
        next += &format!("    a{map}' = {chain}\n");
        same.push(format!("a{map} == {chain}"));
    }
    source += &format!(
        "state t: 0..1\n\ninit {{\n{init}  t = 0\n}}\n\n\
         action go {{\n  require t == 0\n  next {{\n{next}    t' = 1\n  }}\n}}\n\n\
         step {{ go }}\n\ninvariant hold {{ t == 0 || ({}) }}\n\nspec main {{ allow Deadlock }}\n",
        same.join(" && ")
    );
    let root = temporary(test);
    let model = root.join("chains.tal");
    std::fs::write(&model, source).unwrap();
    let path = model.to_str().unwrap();
    let binders = map_eq_binders(&saved_smt_at(path, &root.join("smt"), "2"));
    let forms = equality_forms(path, "2", &root.join("log"));
    let log = std::fs::read_to_string(root.join("log/engine.jsonl")).unwrap();
    let _ = std::fs::remove_dir_all(&root);
    assert!(!binders.is_empty(), "the small form keeps the quantifier");
    assert_eq!(forms["hold"], ("small".to_owned(), 0), "{forms:?}");
    let kept = log
        .lines()
        .map(|line| serde_json::from_str::<Value>(line).unwrap())
        .filter(|event| event["event"] == "map_equality_budget")
        .map(|event| event["finite_quantifiers_kept"].as_u64().unwrap())
        .max();
    assert!(
        kept > Some(0),
        "the counter names the kept quantifiers: {log}"
    );
}
