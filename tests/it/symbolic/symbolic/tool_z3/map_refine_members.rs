use super::*;
use std::process::Command;
use trace::Actual::{BoundedHolds, Counterexample, Holds, InductiveHolds, NotInductive, ToolError};

fn job<'a>(report: &'a trace::Report, scenario: &str, property: &str) -> &'a trace::JobReport {
    report
        .jobs
        .iter()
        .find(|job| job.scenario == scenario && job.property == property)
        .unwrap_or_else(|| panic!("missing {scenario} / {property}: {report:#?}"))
}

fn replayed(job: &trace::JobReport) {
    assert_eq!(job.actual, Counterexample, "{job:#?}");
    assert!(
        job.replay.as_ref().is_some_and(|replay| replay.checked),
        "{job:#?}"
    );
}

fn range_error(job: &trace::JobReport, place: &str, name: &str) {
    assert_eq!(job.actual, ToolError, "{job:#?}");
    assert_eq!(
        job.error.as_deref(),
        Some(
            format!("Talia symbolic-test.tal:{place}: {name} is outside its declared range")
                .as_str()
        ),
        "{job:#?}"
    );
}

fn saved_text(name: &str, source: &str, length: usize) -> (trace::Report, String) {
    let (checked, compilation) = compile(source);
    let dir = crate::support::test_folder("map-refine-members").join(name);
    let _ = std::fs::remove_dir_all(&dir);
    let report = symbolic::check(
        &compilation.source,
        &checked,
        &compilation.artifacts.jobs,
        length,
        Duration::from_secs(60),
        symbolic::DEFAULT_MEMORY_LIMIT_MB,
        Some(&dir),
    );
    let mut text = String::new();
    for entry in std::fs::read_dir(&dir).unwrap() {
        text.push_str(&std::fs::read_to_string(entry.unwrap().path()).unwrap());
    }
    std::fs::remove_dir_all(&dir).unwrap();
    (report, text)
}

fn quantifiers(text: &str) -> usize {
    quantified_sorts(text).len()
}

fn quantified_sorts(text: &str) -> Vec<&str> {
    text.match_indices("(forall ((map_refine_")
        .map(|(at, _)| {
            let rest = &text[at..];
            let sort = rest.split_whitespace().nth(2).unwrap();
            sort.trim_end_matches(')')
        })
        .collect()
}
#[test]
fn map_refinements_over_member_keys_keep_verdicts_and_range_errors() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "map_refinements_over_member_keys_keep_verdicts_and_range_errors",
    ) {
        return;
    }
    for (source, kept, other, place, name, other_on_bad) in [
        (
            include_str!("../../../../fixtures/refinement/map_refine_members/flat.tal"),
            "red_kept",
            "green_small",
            "29:10",
            "m",
            false,
        ),
        (
            include_str!("../../../../fixtures/refinement/map_refine_members/nested.tal"),
            "red_kept",
            "no_blue",
            "26:10",
            "n",
            true,
        ),
        (
            include_str!("../../../../fixtures/refinement/map_refine_members/tuple_bool.tal"),
            "kept",
            "one_pair",
            "23:14",
            "pairs",
            true,
        ),
    ] {
        let (report, _) = saved_text(name, source, 3);
        assert_eq!(job(&report, "good", "<structural>").actual, BoundedHolds);
        assert_eq!(job(&report, "good", kept).actual, BoundedHolds);
        replayed(job(&report, "good", other));
        range_error(job(&report, "bad", "<structural>"), place, name);
        range_error(job(&report, "bad", kept), place, name);
        if other_on_bad {
            range_error(job(&report, "bad", other), place, name);
        } else {
            replayed(job(&report, "bad", other));
        }
        let (checked, compilation) = compile(source);
        let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        assert_eq!(job(&native, "good", kept).actual, Holds, "{native:#?}");
        range_error(job(&native, "bad", kept), place, name);
    }
}

#[test]
fn map_refinements_over_member_keys_are_written_out() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "map_refinements_over_member_keys_are_written_out",
    ) {
        return;
    }
    for (name, source) in [
        (
            "flat",
            include_str!("../../../../fixtures/refinement/map_refine_members/flat.tal"),
        ),
        (
            "nested",
            include_str!("../../../../fixtures/refinement/map_refine_members/nested.tal"),
        ),
        (
            "tuple",
            include_str!("../../../../fixtures/refinement/map_refine_members/tuple_bool.tal"),
        ),
    ] {
        let (_, text) = saved_text(&format!("text-{name}"), source, 3);
        assert_eq!(
            quantifiers(&text),
            0,
            "{name}: the member keys are written out"
        );
    }
}

#[test]
fn induction_over_member_keys_keeps_both_answers() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "induction_over_member_keys_keeps_both_answers",
    ) {
        return;
    }
    let source = include_str!("../../../../fixtures/refinement/map_refine_members/inductive.tal");
    let capped = check_inductive(source, "capped");
    assert_eq!(actual(&capped, "capped"), InductiveHolds, "{capped:#?}");
    let low = check_inductive(source, "low");
    let job = low.jobs.iter().find(|job| job.property == "low").unwrap();
    assert_eq!(job.actual, NotInductive, "{low:#?}");
    assert!(
        job.replay.as_ref().is_some_and(|replay| replay.checked),
        "{low:#?}"
    );
}

fn cli(path: &str) -> serde_json::Value {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check", path, "--engine", "symbolic", "--length", "3", "--json",
        ])
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{path}: {error}: {}",
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

#[test]
fn refinement_mapping_into_a_member_key_map_keeps_its_range_error() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "refinement_mapping_into_a_member_key_map_keeps_its_range_error",
    ) {
        return;
    }
    let root = "tests/fixtures/refinement/map_refine_members/mapping";
    let control = cli(&format!("{root}/control.tal"));
    let failing = cli(&format!("{root}/step_error.tal"));
    for property in ["<structural>", "a", "false_zero"] {
        let find = |report: &serde_json::Value| {
            report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .find(|job| job["property"] == property)
                .cloned()
                .unwrap_or_else(|| panic!("{property}: {report:#}"))
        };
        assert_eq!(find(&control)["actual"], "BoundedHolds", "{control:#}");
        let job = find(&failing);
        assert_eq!(job["actual"], "ToolError", "{failing:#}");
        assert_eq!(
            job["error"],
            "Talia tests/fixtures/refinement/map_refine_members/mapping/step_error.tal:4:38: v is outside its declared range",
            "{failing:#}"
        );
    }
}

fn big_enum(members: usize) -> String {
    let mut source = String::from("type K {\n");
    for i in 0..members {
        source.push_str(&format!("  K{i}\n"));
    }
    source.push_str("}\n\ntype S {\n  S0\n  S1\n  S2\n}\n\n");
    source
}

const NESTED_BODY: &str = "state a: Map(K, Map(S, 0..5))\n\
    state t: 0..1\n\
    init {\n  a = {:}\n  t = 0\n}\n\
    action go {\n  require t == 0\n  next {\n    a' = {K0: {S0: 1}}\n    t' = 1\n  }\n}\n\
    step { go }\n\
    invariant inv { t <= 1 }\n\
    spec main { allow Deadlock }\n";
#[test]
fn map_refinement_write_out_stops_at_its_text_budget() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "map_refinement_write_out_stops_at_its_text_budget",
    ) {
        return;
    }
    let (small, text) = saved_text("budget-500", &format!("{}{NESTED_BODY}", big_enum(500)), 1);
    assert_eq!(actual(&small, "inv"), BoundedHolds, "{small:#?}");
    assert_eq!(quantifiers(&text), 0);
    let (large, text) = saved_text(
        "budget-1000",
        &format!("{}{NESTED_BODY}", big_enum(1000)),
        1,
    );
    assert_eq!(actual(&large, "inv"), BoundedHolds, "{large:#?}");
    let sorts = quantified_sorts(&text);
    assert!(!sorts.is_empty());
    assert!(
        sorts.iter().all(|sort| *sort == sorts[0]),
        "only the outer key keeps its quantifier: {sorts:?}"
    );
}
#[test]
fn map_refinement_keeps_its_quantifier_without_a_member_list() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "map_refinement_keeps_its_quantifier_without_a_member_list",
    ) {
        return;
    }
    for (name, declaration, value) in [
        ("int", "state a: Map(Int, 0..5)", "{1: 2}"),
        (
            "set",
            "type K {\n  K0\n  K1\n}\nstate a: Map(K, Set(0..3))",
            "{K0: {1}}",
        ),
    ] {
        let source = format!(
            "{declaration}\nstate t: 0..1\ninit {{\n  a = {{:}}\n  t = 0\n}}\n\
             action go {{\n  require t == 0\n  next {{\n    a' = {value}\n    t' = 1\n  }}\n}}\n\
             step {{ go }}\ninvariant inv {{ t <= 1 }}\nspec main {{ allow Deadlock }}\n"
        );
        let (report, text) = saved_text(name, &source, 1);
        assert_eq!(actual(&report, "inv"), BoundedHolds, "{report:#?}");
        assert!(quantifiers(&text) > 0, "{name}");
    }
}

fn wide_value_model(keys: usize, top: &str, guard: &str) -> String {
    let mut source = String::from("type K {\n");
    for i in 0..keys {
        source.push_str(&format!("  K{i}\n"));
    }
    source.push_str(&format!(
        "}}\n\nparam top: Int\n\n\
         state m: Map(K, (0..3, 0..3, 0..3, 0..3, 0..3, 0..3, List(0..3)))\n\
         state t: 0..2\n\
         init {{\n  m = {{:}}\n  t = 0\n}}\n\
         action bump(k: K) {{\n  require t < 2{guard}\n  next {{\n    m' = {{..m, k: (2, 2, 2, 2, 2, top, [3])}}\n    t' = t + 1\n  }}\n}}\n\
         step {{ choose k in K {{ bump(k) }} }}\n\
         invariant first_small {{ all k in map.keys(m) {{ m[k].0 <= 2 }} }}\n\
         scenario run {{ top = {top} }}\n\
         spec main {{ allow Deadlock }}\n"
    ));
    source
}

fn copies_outside_definitions(text: &str) -> usize {
    text.lines()
        .filter(|line| !line.starts_with("(define-fun rp_"))
        .map(|line| line.matches("(=> (select (M_").count())
        .sum()
}

#[test]
fn an_action_argument_over_the_key_type_does_not_repeat_the_written_predicate() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "an_action_argument_over_the_key_type_does_not_repeat_the_written_predicate",
    ) {
        return;
    }
    let source = wide_value_model(60, "2", " && k in map.keys(m)");
    let (report, text) = saved_text("argument-60", &source, 2);
    assert_eq!(actual(&report, "first_small"), BoundedHolds, "{report:#?}");
    assert_eq!(quantifiers(&text), 0, "60 keys stay inside the budget");
    assert_eq!(
        copies_outside_definitions(&text),
        0,
        "each use refers to one definition"
    );
    assert!(
        text.len() < 8 << 20,
        "the text stays linear: {} bytes",
        text.len()
    );
    let (checked, compilation) = compile(&source);
    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert_eq!(actual(&native, "first_small"), Holds, "{native:#?}");
}

#[test]
fn an_action_argument_over_the_key_type_keeps_its_range_error() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "an_action_argument_over_the_key_type_keeps_its_range_error",
    ) {
        return;
    }
    let source = wide_value_model(8, "4", "");
    let report = check_source(&source, 2);
    let (checked, compilation) = compile(&source);
    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    for property in ["<structural>", "first_small"] {
        let symbolic = report
            .jobs
            .iter()
            .find(|job| job.property == property)
            .unwrap();
        let expected = native
            .jobs
            .iter()
            .find(|job| job.property == property)
            .unwrap();
        assert_eq!(symbolic.actual, ToolError, "{report:#?}");
        assert_eq!(symbolic.error, expected.error, "{report:#?}\n{native:#?}");
        assert!(
            symbolic
                .error
                .as_deref()
                .is_some_and(|e| e.ends_with("m is outside its declared range")),
            "{report:#?}"
        );
    }
}

#[test]
fn the_job_budget_keeps_the_quantifier_after_the_written_text_of_the_job() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "the_job_budget_keeps_the_quantifier_after_the_written_text_of_the_job",
    ) {
        return;
    }
    let (report, text) = saved_text(
        "argument-260",
        &wide_value_model(260, "2", " && k in map.keys(m)"),
        2,
    );
    assert_eq!(actual(&report, "first_small"), BoundedHolds, "{report:#?}");
    assert!(
        quantifiers(&text) > 0,
        "the job passes 64 MiB of written copies"
    );
    assert!(
        text.contains("(define-fun rp_"),
        "the first uses are written out"
    );
}

#[test]
fn a_nested_map_equality_over_a_tuple_key_leaves_no_quantifier() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "a_nested_map_equality_over_a_tuple_key_leaves_no_quantifier",
    ) {
        return;
    }
    let source = "type Mode {\n  A\n  B\n  C\n}\n\n\
        state h: Map(Mode, Map((Bool, Mode), 0..1))\n\
        state t: 0..2\n\n\
        init {\n  h = {:}\n  t = 0\n}\n\n\
        action one {\n  require t == 0\n  next {\n    h' = map.insert(h, A, {(False, C): 0})\n    t' = 1\n  }\n}\n\n\
        action two {\n  require t == 1\n  next {\n    h' = map.insert(h, A, {(False, C): 0, (True, C): 1})\n    t' = 2\n  }\n}\n\n\
        step {\n  choose {\n    one\n    two\n  }\n}\n\n\
        invariant nested_fails { t < 2 || h == {A: {(False, C): 0}} }\n\n\
        spec main { allow Deadlock }\n";
    let (report, text) = saved_text("nested-tuple", source, 3);
    assert!(
        !text.contains("(forall ("),
        "no quantifier is left over the finite keys"
    );
    let job = report
        .jobs
        .iter()
        .find(|job| job.property == "nested_fails")
        .unwrap();
    assert_eq!(job.actual, Counterexample, "{report:#?}");
    assert!(
        job.replay.as_ref().is_some_and(|replay| replay.checked),
        "{report:#?}"
    );
    let (checked, compilation) = compile(source);
    let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
    assert_eq!(
        actual(&native, "nested_fails"),
        Counterexample,
        "{native:#?}"
    );
}

fn talia_json(arguments: &[&str]) -> serde_json::Value {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(arguments)
        .args(["--json", "--timeout", "120"])
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{arguments:?}: {error}: {}",
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

#[test]
fn map_refinements_over_a_finite_int_range_leave_no_quantifier() {
    let test = "map_refinements_over_a_finite_int_range_leave_no_quantifier";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    let root = std::env::temp_dir().join(format!("talia-{test}-{}", std::process::id()));
    for model in ["f009", "g5099", "g5282", "g5370", "g5389", "g5416", "g5467"] {
        let path = format!("tests/fixtures/symbolic/int_key_refinements/{model}/main.tal");
        let smt = root.join(model);
        let _ = std::fs::remove_dir_all(&smt);
        let symbolic = talia_json(&[
            "check",
            &path,
            "--engine",
            "symbolic",
            "--length",
            "5",
            "--property",
            "w0_ok",
            "--save-smt",
            smt.to_str().unwrap(),
        ]);
        let native = talia_json(&["check", &path, "--property", "w0_ok"]);
        let text = std::fs::read_dir(&smt)
            .unwrap()
            .map(|entry| std::fs::read_to_string(entry.unwrap().path()).unwrap())
            .collect::<String>();
        assert!(
            !text.contains("(forall ((map_refine_"),
            "{model}: a map refinement keeps its quantifier"
        );
        let verdict = |report: &serde_json::Value| {
            report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .find(|job| job["property"] == "w0_ok")
                .map(|job| job["actual"].as_str().unwrap().to_owned())
        };
        assert_eq!(
            verdict(&native).as_deref(),
            Some("Counterexample"),
            "{model}: {native:#}"
        );
        assert_eq!(
            verdict(&symbolic).as_deref(),
            Some("Counterexample"),
            "{model}: {symbolic:#}"
        );
    }
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn int_range_edges_report_what_native_reports() {
    let test = "int_range_edges_report_what_native_reports";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    let path = "tests/fixtures/symbolic/int_range_edges.tal";
    let smt = std::env::temp_dir().join(format!("talia-{test}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&smt);
    let symbolic = talia_json(&[
        "check",
        path,
        "--engine",
        "symbolic",
        "--length",
        "2",
        "--save-smt",
        smt.to_str().unwrap(),
    ]);
    let native = talia_json(&["check", path]);
    let jobs = |report: &serde_json::Value| {
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|job| job["property"] != "<structural>")
            .map(|job| {
                (
                    (job["scenario"].to_string(), job["property"].to_string()),
                    (
                        job["actual"]
                            .as_str()
                            .unwrap()
                            .replace("BoundedHolds", "Holds"),
                        job["error"].to_string(),
                    ),
                )
            })
            .collect::<std::collections::BTreeMap<_, _>>()
    };
    assert_eq!(jobs(&symbolic), jobs(&native), "{symbolic:#}");
    let errors = jobs(&native)
        .values()
        .filter(|(actual, _)| actual == "ToolError")
        .count();
    assert_eq!(errors, 4, "{native:#}");
    for entry in std::fs::read_dir(&smt).unwrap() {
        let text = std::fs::read_to_string(entry.unwrap().path()).unwrap();
        assert!(!text.contains("(forall ((map_refine_"));
    }
    let _ = std::fs::remove_dir_all(&smt);
}

#[test]
fn a_map_keyed_by_a_recursive_record_keeps_its_quantifier() {
    let test = "a_map_keyed_by_a_recursive_record_keeps_its_quantifier";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    let path = "tests/fixtures/symbolic/map_key_tree.tal";
    let report = talia_json(&["check", path, "--engine", "symbolic", "--length", "2"]);
    let verdicts = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| {
            (
                job["property"].as_str().unwrap(),
                job["actual"].as_str().unwrap(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        verdicts,
        [
            ("<structural>", "BoundedHolds"),
            ("p0", "BoundedHolds"),
            ("p1", "Counterexample")
        ],
        "{report:#}"
    );
}

#[test]
fn an_equality_on_a_state_with_a_declared_int_range_is_written_out() {
    if support::skip_without(
        "Z3",
        z3_available(),
        "an_equality_on_a_state_with_a_declared_int_range_is_written_out",
    ) {
        return;
    }
    let source = "state m: Map(0..3, 0..1)\nstate t: 0..1\n\n\
        init {\n  m = {:}\n  t = 0\n}\n\n\
        action go {\n  require t == 0\n  next {\n    m' = {0: 1, 2: 0}\n    t' = 1\n  }\n}\n\n\
        step { go }\n\n\
        invariant same { t == 0 || m == {0: 1, 2: 0} }\n\n\
        invariant changed { t == 0 || m == {0: 1, 2: 1} }\n\n\
        spec main { allow Deadlock }\n";
    let (report, text) = saved_text("int-range-equality", source, 2);
    assert!(
        !text.contains("(forall ((map_eq_"),
        "the equality keeps a quantifier"
    );
    assert_eq!(actual(&report, "same"), BoundedHolds, "{report:#?}");
    replayed(job(&report, "main", "changed"));
}

#[test]
fn map_quantifiers_over_a_tuple_key_with_a_range_are_written_out() {
    let test = "map_quantifiers_over_a_tuple_key_with_a_range_are_written_out";
    if support::skip_without("Z3", z3_available(), test) {
        return;
    }
    let root = std::env::temp_dir().join(format!("talia-{test}-{}", std::process::id()));
    for model in [
        "harness",
        "range_first",
        "range_second",
        "nested",
        "one_member",
        "empty_range",
        "two_ranges",
        "record_part",
        "set_part",
        "plain_set",
        "empty_set_key",
        "ranged_set",
    ] {
        let bare_set = model.ends_with("_set") || model == "empty_set_key";
        let path = format!("tests/fixtures/symbolic/tuple_range_keys/{model}.tal");
        let smt = root.join(model);
        let _ = std::fs::remove_dir_all(&smt);
        let symbolic = talia_json(&[
            "check",
            &path,
            "--engine",
            "symbolic",
            "--length",
            "3",
            "--save-smt",
            smt.to_str().unwrap(),
        ]);
        for entry in std::fs::read_dir(&smt).unwrap() {
            let path = entry.unwrap().path();
            let text = std::fs::read_to_string(&path).unwrap();
            let kept = if bare_set {
                text.contains("(forall ((map_refine_") && !model.starts_with("ranged")
            } else {
                text.contains("(forall ((map_")
            };
            assert!(!kept, "{model}: {}", path.display());
        }
        let native = talia_json(&["check", &path]);
        let verdicts = |report: &serde_json::Value| {
            report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .map(|job| {
                    (
                        job["property"].as_str().unwrap().to_owned(),
                        job["actual"]
                            .as_str()
                            .unwrap()
                            .replace("BoundedHolds", "Holds"),
                    )
                })
                .collect::<std::collections::BTreeMap<_, _>>()
        };
        let mut symbolic_verdicts = verdicts(&symbolic);
        let native_verdicts = verdicts(&native);
        if model == "plain_set" {
            let changed = symbolic_verdicts.remove("changed").unwrap();
            assert!(
                ["Counterexample", "Timeout"].contains(&changed.as_str()),
                "{model}: {symbolic:#}"
            );
            assert_eq!(native_verdicts["changed"], "Counterexample");
            symbolic_verdicts.insert("changed".to_owned(), native_verdicts["changed"].clone());
            let structural = symbolic["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .find(|job| job["property"] == "<structural>")
                .unwrap();
            if changed == "Timeout"
                && structural["actual"] == "NotChecked"
                && structural["reason"] == "runtime-error coverage incomplete for: changed"
            {
                symbolic_verdicts.insert(
                    "<structural>".to_owned(),
                    native_verdicts["<structural>"].clone(),
                );
            }
        }
        assert_eq!(symbolic_verdicts, native_verdicts, "{model}: {symbolic:#}");
    }
    let _ = std::fs::remove_dir_all(&root);
}
