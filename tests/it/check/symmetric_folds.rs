use crate::support;
use serde_json::Value;
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::Command,
};

struct Run {
    code: Option<i32>,
    report: Option<Value>,
    stderr: String,
}

impl Run {
    fn jobs(&self) -> BTreeMap<String, (String, Option<u64>)> {
        let Some(report) = &self.report else {
            panic!("no report: {}", self.stderr);
        };
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|job| {
                (
                    job["property"].as_str().unwrap().to_string(),
                    (
                        job["actual"].as_str().unwrap().to_string(),
                        job["states"].as_u64(),
                    ),
                )
            })
            .collect()
    }
}

fn run(path: &Path, engine: &str) -> Run {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(path)
        .args(["--engine", engine, "--json", "--timeout", "120"])
        .args(if engine == "tlc" {
            &["--workers", "1"][..]
        } else {
            &[][..]
        })
        .output()
        .unwrap();
    Run {
        code: output.status.code(),
        report: serde_json::from_slice(&output.stdout).ok(),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

fn directory(name: &str) -> PathBuf {
    let directory =
        std::env::temp_dir().join(format!("talia-symfold-{name}-{}", std::process::id()));
    fs::create_dir_all(&directory).unwrap();
    directory
}

fn fixture(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("tests/fixtures/symmetry/{name}"))
}

fn model(size: usize, symmetric: bool, properties: &str) -> String {
    let members = ["P1", "P2", "P3"][..size].join(", ");
    let spec = if symmetric {
        "spec main { symmetric ps }"
    } else {
        "spec main {}"
    };
    format!(
        "use talia:functions {{ fold_set, fold_function, fold_function_on, sum_by, inverse }}
use talia:graphs
use talia:bags

type P {{
  P1
  P2
  P3
  NoP
}}

const ps = {{{members}}}

state order: List(P)

init {{ order = [] }}

action vote(p: P) {{
  require !list.contains(order, p)
  next {{ order' = order + [p] }}
}}

step {{
  choose {{
    choose p in ps {{ vote(p) }}
    next {{ }}
  }}
}}

derived voted = {{p in ps | list.contains(order, p)}}
derived votes = {{p in ps |-> if list.contains(order, p) {{ 1 }} else {{ 0 }}}}
derived slots = {{i in 0..(order.size - 1) |-> order[i]}}

fn add_int(total: Int, value: Int) -> Int {{ total + value }}

fn the_one(a: P, b: P) -> P
  requires a == NoP || b == NoP || a == b
{{
  if a == NoP {{ b }} else {{ a }}
}}

{properties}

{spec}
"
    )
}

const ACCEPTED: &[(&str, &str, &str)] = &[
    (
        "plus",
        "fold_set(ps, fn(acc, p) { acc + votes[p] }, 0) == voted.size",
        "fold_set(ps, fn(acc, p) { acc + votes[p] }, 0) < 2",
    ),
    (
        "times",
        "fold_set(ps, fn(acc, p) { acc * (votes[p] + 1) }, 1) == int.pow(2, voted.size)",
        "fold_set(ps, fn(acc, p) { acc * (votes[p] + 1) }, 1) < 4",
    ),
    (
        "and",
        "fold_set(ps, fn(acc, p) { acc && (p in voted) }, True) == (voted == ps)",
        "!fold_set(ps, fn(acc, p) { acc && (p in voted) }, True)",
    ),
    (
        "or",
        "fold_set(ps, fn(acc, p) { acc || (p in voted) }, False) == (voted.size > 0)",
        "!fold_set(ps, fn(acc, p) { (p in voted) || acc }, False)",
    ),
    (
        "union",
        "fold_set(ps, fn(acc, p) { acc union {q in ps | q == p && (q in voted)} }, {q in ps | False}) == voted",
        "fold_set(ps, fn(acc, p) { {q in ps | q == p && (q in voted)} union acc }, {q in ps | False}).size < 2",
    ),
    (
        "intersect",
        "fold_set(ps, fn(acc, p) { acc intersect {q in ps | q == p || (p in voted)} }, ps).size <= 1 || voted == ps",
        "fold_set(ps, fn(acc, p) { acc intersect {q in ps | q == p || (p in voted)} }, ps).size < 2",
    ),
    (
        "min",
        "fold_set(ps, fn(acc, p) { min(acc, votes[p]) }, 5) == (if voted == ps { 1 } else { 0 })",
        "fold_set(ps, fn(acc, p) { min(votes[p], acc) }, 5) < 1",
    ),
    (
        "max",
        "fold_set(ps, fn(acc, p) { max(acc, votes[p]) }, 0) == (if voted.size > 0 { 1 } else { 0 })",
        "fold_set(ps, fn(acc, p) { max(acc, votes[p]) }, 0) < 1",
    ),
    (
        "set_union",
        "fold_set(ps, fn(acc, p) { set.union(acc, {q in ps | q == p && (q in voted)}) }, {q in ps | False}) == voted",
        "fold_set(ps, fn(acc, p) { set.union(acc, {q in ps | q == p && (q in voted)}) }, {q in ps | False}).size < 2",
    ),
    (
        "set_intersect",
        "fold_set(ps, fn(acc, p) { set.intersect(acc, {q in ps | q == p || (p in voted)}) }, ps).size <= 1 || voted == ps",
        "fold_set(ps, fn(acc, p) { set.intersect(acc, {q in ps | q == p || (p in voted)}) }, ps).size < 2",
    ),
    (
        "named",
        "fold_function(votes, add_int, 0) == voted.size",
        "fold_function(votes, add_int, 0) < 2",
    ),
    (
        "function_on",
        "fold_function_on(votes, ps, fn(acc, v) { let w = v * 2\n acc + w }, 0) == 2 * voted.size",
        "fold_function_on(votes, ps, fn(acc, v) { acc + v }, 0) < 2",
    ),
    (
        "sum_by",
        "sum_by(ps, fn(p) { votes[p] }) == voted.size",
        "sum_by(ps, fn(p) { votes[p] }) < 2",
    ),
    (
        "integer_keys",
        "fold_function(slots, fn(acc, v) { acc + [v] }, []) == order",
        "fold_function(slots, fn(acc, v) { acc + [v] }, []).size < 2",
    ),
    (
        "flat_join",
        "fold_set({if p in voted && voted.size == 1 { p } else { NoP } for p in ps}, the_one, NoP) in ({NoP} union voted)",
        "fold_set({if p in voted && voted.size == 1 { p } else { NoP } for p in ps}, the_one, NoP) == NoP",
    ),
    (
        "graphs",
        "graphs.reachable({(p, q) for p in voted, q in voted}, voted) == voted",
        "graphs.reachable({(p, q) for p in voted, q in voted}, voted).size < 2",
    ),
    (
        "bags",
        "bags.sum(bags.image({p in ps |-> 1}, fn(p) { votes[p] })) == voted.size",
        "bags.sum(bags.image({p in ps |-> 1}, fn(p) { votes[p] })) < 2",
    ),
];

fn accepted_properties() -> String {
    ACCEPTED
        .iter()
        .map(|(name, holds, fails)| {
            format!("invariant h_{name} {{ {holds} }}\n\ninvariant c_{name} {{ {fails} }}\n")
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn full_states(size: usize) -> u64 {
    match size {
        2 => 5,
        3 => 16,
        _ => unreachable!(),
    }
}

#[test]
fn differential_accepted_forms_over_two_and_three_values() {
    let directory = directory("differential");
    for size in [2, 3] {
        let mut results = Vec::new();
        for symmetric in [false, true] {
            let path = directory.join(format!("model-{size}-{symmetric}.tal"));
            fs::write(&path, model(size, symmetric, &accepted_properties())).unwrap();
            let run = run(&path, "native");
            assert_eq!(
                run.code,
                Some(1),
                "n={size} symmetric={symmetric}: {}",
                run.stderr
            );
            results.push(run.jobs());
        }
        let (plain, reduced) = (&results[0], &results[1]);
        for (name, _, _) in ACCEPTED {
            let holds = format!("h_{name}");
            let fails = format!("c_{name}");
            assert_eq!(plain[&holds].0, "Holds", "n={size} {holds}: {plain:?}");
            assert_eq!(reduced[&holds].0, "Holds", "n={size} {holds}: {reduced:?}");
            assert_eq!(plain[&fails].0, "Counterexample", "n={size} {fails}");
            assert_eq!(reduced[&fails].0, "Counterexample", "n={size} {fails}");
            assert_eq!(plain[&holds].1, Some(full_states(size)), "n={size} {holds}");
            assert_eq!(reduced[&holds].1, Some(size as u64 + 1), "n={size} {holds}");
        }
    }
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn a_fold_that_keeps_the_order_is_rejected_under_symmetric() {
    let path = fixture("fold-order.tal");
    let source = fs::read_to_string(&path).unwrap();
    let rejected = run(&path, "native");
    assert_eq!(rejected.code, Some(2), "{}", rejected.stderr);
    let (line, column) = place(&source, "fold_set(nodes");
    assert!(
        rejected.stderr.contains(&format!(
            "fold-order.tal:{line}:{column}: symmetric nodes: fold_set visits the values of nodes in an order that a permutation changes, and its operation can depend on that order"
        )),
        "{}",
        rejected.stderr
    );
    let help = format!("help: {FOLD_HELP}, or remove nodes from symmetric in spec main")
        .replace("{reader}", "fold_set");
    assert!(rejected.stderr.contains(&help), "{}", rejected.stderr);
    let directory = directory("repro");
    let plain = directory.join("fold-order.tal");
    fs::write(
        &plain,
        source.replace("spec main { symmetric nodes }", "spec main {}"),
    )
    .unwrap();
    assert_eq!(
        run(&plain, "native").jobs()["first_is_owner"].0,
        "Counterexample"
    );
    fs::remove_dir_all(directory).unwrap();
}

#[test]
fn a_pick_through_a_let_in_a_helper_is_rejected_under_symmetric() {
    let path = fixture("pick-through-let.tal");
    let source = fs::read_to_string(&path).unwrap();
    let rejected = run(&path, "native");
    assert_eq!(rejected.code, Some(2), "{}", rejected.stderr);
    let (line, column) = place(&source, "first(nodes)");
    assert!(
        rejected.stderr.contains(&format!(
            "pick-through-let.tal:{line}:{column}: symmetric nodes: pick can choose a different value after a permutation of nodes"
        )),
        "{}",
        rejected.stderr
    );
    let directory = directory("pick");
    let plain = directory.join("pick-through-let.tal");
    fs::write(
        &plain,
        source.replace("spec main { symmetric nodes }", "spec main {}"),
    )
    .unwrap();
    assert_eq!(
        run(&plain, "native").jobs()["first_is_owner"].0,
        "Counterexample"
    );
    fs::remove_dir_all(directory).unwrap();
}

const FOLD_HELP: &str = "write the operation as acc + e, acc * e, acc && e, acc || e, acc union e, acc intersect e, min(acc, e) or max(acc, e), where e does not read acc, or use sum_by; or remove {reader} from this expression";

const REJECTED: &[(&str, &str, &str, &str)] = &[
    (
        "",
        "fold_set(ps, fn(acc, p) { acc - votes[p] }, 0) < 5",
        "fold_set(ps",
        "fold_set",
    ),
    (
        "",
        "fold_set(ps, fn(acc, p) { acc + (if acc > 0 { 1 } else { votes[p] }) }, 0) < 5",
        "fold_set(ps",
        "fold_set",
    ),
    (
        "",
        "fold_set(ps, fn(acc, p) { acc + [p] }, []).size < 5",
        "fold_set(ps",
        "fold_set",
    ),
    (
        "",
        "fold_set(ps, fn(acc, p) { list.append(acc, p) }, []).size < 5",
        "fold_set(ps",
        "fold_set",
    ),
    (
        "fn capped(total: Int, value: Int) -> Int\n  requires total < 9\n{\n  total + value\n}",
        "fold_function(votes, capped, 0) < 5",
        "fold_function(votes",
        "fold_function",
    ),
    (
        "",
        "fold_function(votes, fn(acc, v) { acc - v }, 0) < 5",
        "fold_function(votes",
        "fold_function",
    ),
    (
        "",
        "fold_function_on(votes, ps, fn(acc, v) { acc - v }, 0) < 5",
        "fold_function_on(votes",
        "fold_function_on",
    ),
    (
        "fn first_voter(a: P, b: P) -> P { if a == NoP { b } else { a } }",
        "fold_set({if p in voted { p } else { NoP } for p in ps}, first_voter, NoP) != NoP || voted.size == 0",
        "fold_set({if",
        "fold_set",
    ),
    (
        "fn listed(items: Set(a)) -> List(a) {\n  let same = items\n  fold_set(same, fn(acc, x) { acc + [x] }, [])\n}",
        "listed(ps).size < 5",
        "listed(ps)",
        "fold_set",
    ),
    (
        "",
        "inverse(votes).size < 5",
        "inverse(votes)",
        "functions.inverse",
    ),
];

fn place(source: &str, needle: &str) -> (usize, usize) {
    let offset = source
        .find(needle)
        .unwrap_or_else(|| panic!("{needle} in {source}"));
    let before = &source[..offset];
    let line = before.matches('\n').count() + 1;
    let column = offset - before.rfind('\n').map_or(0, |index| index + 1) + 1;
    (line, column)
}

#[test]
fn each_rejected_form_names_the_reader_and_its_place() {
    let directory = directory("rejected");
    for (helper, property, needle, reader) in REJECTED {
        let properties = format!("{helper}\n\ninvariant r {{ {property} }}\n");
        let path = directory.join("model.tal");
        let source = model(3, true, &properties);
        fs::write(&path, &source).unwrap();
        let rejected = run(&path, "native");
        assert_eq!(rejected.code, Some(2), "{property}: {}", rejected.stderr);
        let (line, column) = place(&source, needle);
        let reason = if *reader == "functions.inverse" {
            "functions.inverse keeps one key for each value, and a permutation of ps can change that key".to_string()
        } else {
            format!(
                "{reader} visits the values of ps in an order that a permutation changes, and its operation can depend on that order"
            )
        };
        let help = if *reader == "functions.inverse" {
            "remove functions.inverse from this expression".to_string()
        } else {
            FOLD_HELP.replace("{reader}", reader)
        };
        let expected = format!(
            "model.tal:{line}:{column}: symmetric ps: {reason}\n  help: {help}, or remove ps from symmetric in spec main"
        );
        assert!(
            rejected.stderr.contains(&expected),
            "{property}\nexpected: {expected}\nstderr: {}",
            rejected.stderr
        );
        fs::write(&path, model(3, false, &properties)).unwrap();
        let plain = run(&path, "native");
        assert!(
            matches!(plain.code, Some(0 | 1)),
            "{property}: {}",
            plain.stderr
        );
    }
    fs::remove_dir_all(directory).unwrap();
}

mod tool_tlc {
    use super::*;

    fn tlc(test: &str) -> bool {
        !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
    }

    #[test]
    fn each_accepted_form_keeps_its_verdict_on_tlc() {
        if !tlc("accepted forms") {
            return;
        }
        let directory = directory("tlc");
        for symmetric in [false, true] {
            let path = directory.join(format!("model-{symmetric}.tal"));
            fs::write(&path, model(3, symmetric, &accepted_properties())).unwrap();
            let run = run(&path, "tlc");
            assert_eq!(run.code, Some(1), "symmetric={symmetric}: {}", run.stderr);
            let jobs = run.jobs();
            for (name, _, _) in ACCEPTED {
                assert_eq!(jobs[&format!("h_{name}")].0, "Holds", "{name}: {jobs:?}");
                assert_eq!(
                    jobs[&format!("c_{name}")].0,
                    "Counterexample",
                    "{name}: {jobs:?}"
                );
            }
        }
        fs::remove_dir_all(directory).unwrap();
    }

    #[test]
    fn the_repros_fail_on_tlc_without_symmetric() {
        if !tlc("repros") {
            return;
        }
        let directory = directory("tlc-repro");
        for name in ["fold-order.tal", "pick-through-let.tal"] {
            let source = fs::read_to_string(fixture(name)).unwrap();
            let path = directory.join(name);
            fs::write(
                &path,
                source.replace("spec main { symmetric nodes }", "spec main {}"),
            )
            .unwrap();
            assert_eq!(
                run(&path, "tlc").jobs()["first_is_owner"].0,
                "Counterexample",
                "{name}"
            );
        }
        fs::remove_dir_all(directory).unwrap();
    }
}
