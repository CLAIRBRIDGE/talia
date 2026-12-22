use super::temporal_reads::{json_report, run, talia};
use crate::support;
use std::collections::BTreeMap;

const BASE: &str = "pub state n: Int

init { n = 0 }

pub action go {
  require n < 2
  next { n' = n + 1 }
}

pub invariant up { n' > n }

pub invariant small { n <= 1 }
";

const PLAIN: &str = "use mid

inst a = mid()

step { a.go }

spec main { allow Deadlock }
";

const INDEXED: &str = "use mid

inst cs[i in 0..1] = mid()

step { choose i in 0..1 { cs[i].go } }

spec main { allow Deadlock }
";

const OUTER: &str = "use mid

inst c = mid()

action run { c.go }
";

const NESTED: &str = "use outer

inst o = outer()

step { o.run }

spec main { allow Deadlock }
";

const TWO: &str = "use mid1
use mid2

inst a = mid1()

inst b = mid2()

step {
  choose {
    a.go
    b.go
  }
}

spec main { allow Deadlock }
";

const BOTH: &str = "use base *
use mid

inst a = mid()

step {
  choose {
    go
    a.go
  }
}

spec main { allow Deadlock }
";

const LIB: &str = "use base *

action run { go }

invariant low { n <= 1 }
";

const LIB_ENTRY: &str = "use lib *
use mid

inst a = mid()

step {
  choose {
    run
    a.go
  }
}

spec main { allow Deadlock }
";

const MAPPED_TAIL: &str = "
step { go }

spec main { allow Deadlock }
";

const MAPPED: &str = "use mid

state x: Int

init { x = 0 }

action tick {
  require x < 2
  next { x' = x + 1 }
}

inst a = mid() maps { n = x }

step { tick }

spec main {
  allow Deadlock
  refines a
}
";

fn states(name: &str, files: &[(&str, &str)]) -> String {
    let output = talia(name, files, &["--timeout", "120"]);
    let text = String::from_utf8_lossy(&output.stdout).to_string();
    text.lines().next().unwrap_or_default().to_string()
}

fn refs<'a>(files: &'a [(&'static str, String)]) -> Vec<(&'a str, &'a str)> {
    files
        .iter()
        .map(|(file, text)| (*file, text.as_str()))
        .collect()
}

fn jobs(pairs: &[(&str, &str)]) -> BTreeMap<String, String> {
    pairs
        .iter()
        .map(|(name, verdict)| (name.to_string(), verdict.to_string()))
        .collect()
}

type Form = (
    &'static str,
    Vec<(&'static str, String)>,
    Vec<(&'static str, String)>,
    &'static str,
    Vec<(&'static str, &'static str)>,
);

fn forms() -> Vec<Form> {
    let star = "use base *\n".to_string();
    let base = BASE.to_string();
    let split = |entry: &str, mid: &str| {
        vec![
            ("main.tal", entry.to_string()),
            ("mid.tal", mid.to_string()),
            ("base.tal", base.clone()),
        ]
    };
    let one = |entry: &str| vec![("main.tal", entry.to_string()), ("mid.tal", base.clone())];
    let plain_jobs = vec![("a.up", "H"), ("a.small", "Counterexample")];
    let mut chain = split(PLAIN, "use mid2 *\n");
    chain.push(("mid2.tal", star.clone()));
    let mut nested = split(NESTED, &star);
    nested.push(("outer.tal", OUTER.to_string()));
    let mut nested_one = one(NESTED);
    nested_one.push(("outer.tal", OUTER.to_string()));
    let two = vec![
        ("main.tal", TWO.to_string()),
        ("mid1.tal", star.clone()),
        ("mid2.tal", star.clone()),
        ("base.tal", base.clone()),
    ];
    let two_one = vec![
        ("main.tal", TWO.to_string()),
        ("mid1.tal", base.clone()),
        ("mid2.tal", base.clone()),
    ];
    vec![
        (
            "star",
            split(PLAIN, &star),
            one(PLAIN),
            "(a.n: Int)",
            plain_jobs.clone(),
        ),
        (
            "named",
            split(PLAIN, "use base { n, go, up, small }\n"),
            one(PLAIN),
            "(a.n: Int)",
            plain_jobs.clone(),
        ),
        ("chain", chain, one(PLAIN), "(a.n: Int)", plain_jobs.clone()),
        (
            "indexed",
            split(INDEXED, &star),
            one(INDEXED),
            "(cs.n: Map(Int, Int))",
            vec![("cs.up", "H"), ("cs[0].small", "Counterexample")],
        ),
        (
            "nested",
            nested,
            nested_one,
            "(o.c.n: Int)",
            vec![("o.c.up", "H"), ("o.c.small", "Counterexample")],
        ),
        (
            "two",
            two,
            two_one,
            "(a.n: Int, b.n: Int)",
            vec![
                ("a.up", "H"),
                ("a.small", "Counterexample"),
                ("b.up", "H"),
                ("b.small", "Counterexample"),
            ],
        ),
    ]
}

fn assert_forms(arguments: &[&str], holds: &str, names: &[&str]) {
    let engine = arguments[1];
    let mut wrong = Vec::new();
    for (form, split, one, want_states, want_jobs) in forms() {
        if !names.contains(&form) {
            continue;
        }
        let want = want_jobs
            .iter()
            .map(|(name, verdict)| {
                let verdict = if *verdict == "H" { holds } else { verdict };
                (name.to_string(), verdict.to_string())
            })
            .collect::<BTreeMap<_, _>>();
        let split_name = format!("loaded-{engine}-{form}-split");
        let one_name = format!("loaded-{engine}-{form}-one");
        if engine == "symbolic" && form == "indexed" {
            for (name, files) in [(&split_name, &split), (&one_name, &one)] {
                let report = json_report(name, &refs(files), arguments);
                let mut jobs = report["jobs"]
                    .as_array()
                    .unwrap_or_else(|| panic!("{name}: {report}"))
                    .iter()
                    .filter(|job| job["property"] != "<structural>");
                assert_eq!(jobs.clone().count(), 2, "{name}: {report}");
                let up = jobs
                    .clone()
                    .find(|job| job["property"] == "cs.up")
                    .unwrap_or_else(|| panic!("{name}: {report}"));
                assert_eq!(up["actual"], holds, "{name}: {report}");
                let small = jobs
                    .find(|job| job["property"] != "cs.up")
                    .unwrap_or_else(|| panic!("{name}: {report}"));
                assert!(
                    matches!(
                        small["property"].as_str(),
                        Some("cs[0].small" | "cs[1].small")
                    ),
                    "{name}: {report}"
                );
                assert_eq!(small["actual"], "Counterexample", "{name}: {report}");
                assert!(small["trace"]["steps"].is_array(), "{name}: {report}");
                assert_eq!(small["replay"]["checked"], true, "{name}: {report}");
            }
            continue;
        }
        let split_jobs = run(&split_name, &refs(&split), arguments);
        let one_jobs = run(&one_name, &refs(&one), arguments);
        if split_jobs != want {
            wrong.push(format!("{form}: split: {split_jobs:?}, by hand: {want:?}"));
        }
        if one_jobs != want {
            wrong.push(format!("{form}: one file: {one_jobs:?}, by hand: {want:?}"));
        }
        if engine == "native" {
            for (name, files) in [(&split_name, &split), (&one_name, &one)] {
                let line = states(name, &refs(files));
                if line != format!("unbounded {want_states}") {
                    wrong.push(format!("{name}: states: {line}"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{arguments:?}:\n{}", wrong.join("\n"));
}

const ALL: [&str; 6] = ["star", "named", "chain", "indexed", "nested", "two"];

#[test]
fn a_file_that_the_module_of_an_instance_loads_is_no_part_of_the_entry() {
    assert_forms(&["--engine", "native"], "Holds", &ALL);
}

#[test]
fn a_file_that_the_module_of_an_instance_loads_is_no_part_of_the_entry_on_z3() {
    let test = "a_file_that_the_module_of_an_instance_loads_is_no_part_of_the_entry_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    let z3 = ["--engine", "symbolic", "--length", "4"];
    assert_forms(&z3, "BoundedHolds", &["star", "indexed", "nested"]);
}

#[test]
fn a_file_loaded_by_its_name_is_no_part_of_the_entry() {
    let mid = "use base

pub action run { base.go }

invariant low { base.n <= 1 }
";
    let entry = PLAIN.replace("a.go", "a.run");
    let files = [
        ("main.tal", entry.as_str()),
        ("mid.tal", mid),
        ("base.tal", BASE),
    ];
    let name = "loaded-qualified";
    assert_eq!(states(name, &files), "unbounded (a.n: Int)");
    assert_eq!(
        run(name, &files, &["--engine", "native"]),
        jobs(&[
            ("a.up", "Holds"),
            ("a.small", "Counterexample"),
            ("a.low", "Counterexample"),
        ])
    );
}

#[test]
fn a_file_that_the_entry_loads_too_is_part_of_the_entry() {
    let files = [
        ("main.tal", BOTH),
        ("mid.tal", "use base *\n"),
        ("base.tal", BASE),
    ];
    let name = "loaded-both";
    assert_eq!(states(name, &files), "unbounded (n: Int, a.n: Int)");
    assert_eq!(
        run(name, &files, &["--engine", "native"]),
        jobs(&[
            ("up", "Counterexample"),
            ("small", "Counterexample"),
            ("a.up", "Holds"),
            ("a.small", "Counterexample"),
        ])
    );
}

#[test]
fn a_file_loaded_through_a_file_of_the_entry_is_part_of_the_entry() {
    let files = [
        ("main.tal", LIB_ENTRY),
        ("lib.tal", LIB),
        ("mid.tal", "use base *\n"),
        ("base.tal", BASE),
    ];
    let name = "loaded-lib";
    assert_eq!(states(name, &files), "unbounded (n: Int, a.n: Int)");
    assert_eq!(
        run(name, &files, &["--engine", "native"]),
        jobs(&[
            ("up", "Counterexample"),
            ("small", "Counterexample"),
            ("low", "Counterexample"),
            ("a.up", "Holds"),
            ("a.small", "Counterexample"),
        ])
    );
}

#[test]
fn the_init_and_the_step_of_a_loaded_file_are_not_those_of_the_entry() {
    let entry = "use mid

state m: Int

init { m = 0 }

inst a = mid()

step { a.go }

spec main { allow Deadlock }
";
    let base = format!("{BASE}\nstep {{ go }}\n");
    let files = [
        ("main.tal", entry),
        ("mid.tal", "use base *\n"),
        ("base.tal", base.as_str()),
    ];
    let name = "loaded-init-step";
    assert_eq!(states(name, &files), "unbounded (m: Int, a.n: Int)");
    assert_eq!(
        run(name, &files, &["--engine", "native"]),
        jobs(&[("a.up", "Holds"), ("a.small", "Counterexample")])
    );
}

#[test]
fn a_file_loaded_by_the_module_of_an_instance_with_maps() {
    let base = format!("{BASE}{MAPPED_TAIL}");
    let split = [
        ("main.tal", MAPPED),
        ("mid.tal", "use base *\n"),
        ("base.tal", base.as_str()),
    ];
    let one = [("main.tal", MAPPED), ("mid.tal", base.as_str())];
    for (name, files) in [("loaded-maps-split", &split[..]), ("loaded-maps-one", &one)] {
        assert_eq!(states(name, files), "unbounded (x: Int)", "{name}");
        assert_eq!(
            run(name, files, &["--engine", "native"]),
            jobs(&[("a", "Holds")]),
            "{name}"
        );
    }
}

#[test]
fn an_instance_of_a_loaded_file_is_an_instance_of_the_template() {
    let owner = "use leaf

inst x = leaf()

pub action run { x.go }
";
    let entry = PLAIN.replace("a.go", "a.run");
    let split = [
        ("main.tal", entry.as_str()),
        ("mid.tal", "use base *\n"),
        ("base.tal", owner),
        ("leaf.tal", BASE),
    ];
    let one = [
        ("main.tal", entry.as_str()),
        ("mid.tal", owner),
        ("leaf.tal", BASE),
    ];
    for (name, files) in [("loaded-inst-split", &split[..]), ("loaded-inst-one", &one)] {
        assert_eq!(states(name, files), "unbounded (a.x.n: Int)", "{name}");
        assert_eq!(
            run(name, files, &["--engine", "native"]),
            jobs(&[("a.x.up", "Holds"), ("a.x.small", "Counterexample")]),
            "{name}"
        );
    }
}

const TYPES: &str = "type Color {
  Red
  Green
}

const lim = 2

fn bump(x: Int) -> Int {
  x + 1
}
";

#[test]
fn a_library_that_the_module_of_an_instance_loads() {
    let cell = "pub state n: Int

pub state c: Color

init {
  n = 0
  c = Red
}

pub action go {
  require n < lim
  next {
    n' = bump(n)
    c' = Green
  }
}

pub invariant small { n <= 1 }
";
    let entry = "use mid

inst a = mid()

inst b = mid()

step {
  choose {
    a.go
    b.go
  }
}

invariant same { a.c == b.c }

spec main { allow Deadlock }
";
    let mid = format!("use lib *\n\n{cell}");
    let whole = format!("{TYPES}\n{cell}");
    let split = [
        ("main.tal", entry),
        ("mid.tal", mid.as_str()),
        ("lib.tal", TYPES),
    ];
    let one = [("main.tal", entry), ("mid.tal", whole.as_str())];
    for (name, files) in [
        ("loaded-types-split", &split[..]),
        ("loaded-types-one", &one),
    ] {
        assert_eq!(
            run(name, files, &["--engine", "native"]),
            jobs(&[
                ("same", "Counterexample"),
                ("a.small", "Counterexample"),
                ("b.small", "Counterexample"),
            ]),
            "{name}"
        );
    }
}

#[test]
fn a_selected_fn_of_the_module_reads_a_fn_of_a_loaded_file() {
    let mid = "use lib *

fn twice(x: Int) -> Int {
  bump(bump(x))
}

pub state n: Int

init { n = 0 }

pub action go {
  require n < lim
  next { n' = bump(n) }
}
";
    let entry = "use mid { twice }

inst a = mid()

step { a.go }

invariant far { a.n < twice(0) }

spec main { allow Deadlock }
";
    let files = [("main.tal", entry), ("mid.tal", mid), ("lib.tal", TYPES)];
    let name = "loaded-selected";
    assert_eq!(states(name, &files), "unbounded (a.n: Int)");
    assert_eq!(
        run(name, &files, &["--engine", "native"]),
        jobs(&[("far", "Counterexample")])
    );
}

mod tool_tlc {
    use super::*;

    #[test]
    fn a_file_that_the_module_of_an_instance_loads_is_no_part_of_the_entry_on_tlc() {
        let test = "a_file_that_the_module_of_an_instance_loads_is_no_part_of_the_entry_on_tlc";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        let tlc = [
            "--engine",
            "tlc",
            "--workers",
            "1",
            "--memory-limit",
            "2667",
        ];
        assert_forms(&tlc, "Holds", &["star", "indexed", "nested"]);
    }
}
