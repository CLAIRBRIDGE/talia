use super::temporal_reads::{cell, error, run, talia};
use crate::support;
use std::collections::BTreeMap;

const BINDERS: &str = "invariant up { n' > n }

temporal l1 {
  always {
    eventually {
      let d = n' - n
      up || d == 0
    }
  }
}

temporal l1i { always { eventually { up || n' - n == 0 } } }

temporal l2 {
  eventually {
    always {
      let d = n' - n
      d > 0 && up
    }
  }
}

temporal l2i { eventually { always { n' - n > 0 && up } } }

temporal l3 {
  always {
    eventually {
      let d = n' - n
      let u = up
      u || d == 0
    }
  }
}

temporal l4 { always { eventually { any k in {n' - n} { up || k == 0 } } } }

temporal l5 { always { eventually { any k in {n' - n} { k == 0 } } } }

temporal l5i { always { eventually { n' - n == 0 } } }

temporal l6 { always { eventually { if n' == n { True } else { False } } } }

temporal l7 { eventually { always { all k in {n' - n} { k > 0 } } } }

temporal l7i { eventually { always { n' - n > 0 } } }

temporal n1 { always { eventually { !(any k in {n' - n} { k != 0 }) } } }

temporal q1 { always { eventually { n >= 0 && any k in {n' - n} { k == 0 } } } }

temporal q2 { eventually { always { any k in {n' - n} { all j in {k} { j > 0 } } } } }

temporal c1 { always { eventually { if n' == 0 { True } else { True } } } }

temporal c2 { eventually { always { if n' > n { True } else { False } } } }

temporal r2 { always { eventually { any k in {n' - n} { !up && k < 0 } } } }
";

const BINDER_TABLE: [(&str, bool, bool); 17] = [
    ("l1", false, true),
    ("l1i", false, true),
    ("l2", true, false),
    ("l2i", true, false),
    ("l3", false, true),
    ("l4", false, true),
    ("l5", false, false),
    ("l5i", false, false),
    ("l6", false, false),
    ("l7", true, false),
    ("l7i", true, false),
    ("n1", false, false),
    ("q1", false, false),
    ("q2", true, false),
    ("c1", false, true),
    ("c2", true, false),
    ("r2", false, true),
];

const PLAIN: &str = "use cell

inst a = cell()

inst b = cell()

step { b.go }

spec main { fair b.go }
";

const INDEXED: &str = "use cell

inst cs[i in 0..1] = cell()

step { cs[1].go }

spec main { fair cs[i].go }
";

fn mapped(names: &[&str]) -> String {
    let checks = |instance: &str| {
        let names = names
            .iter()
            .map(|name| format!("{instance}.{name}"))
            .collect::<Vec<_>>();
        format!("  check {}\n", names.join(", "))
    };
    format!(
        "use cell

state x: Int

state y: Int

init {{
  x = 0
  y = 0
}}

action flip {{ next {{ y' = 1 - y }} }}

inst a = cell() maps {{ n = x }}

inst b = cell() maps {{ n = y }}

step {{ flip }}

spec main {{
  fair flip
{}{}}}
",
        checks("a"),
        checks("b")
    )
}

fn expect(
    wrong: &mut Vec<String>,
    model: &str,
    jobs: &BTreeMap<String, String>,
    key: String,
    want: &str,
) {
    if jobs.get(&key).map(String::as_str) != Some(want) {
        wrong.push(format!("{model}: {key} is not {want}: {jobs:?}"));
    }
}

fn assert_binders(arguments: &[&str], holds: &str, forms: &[&str]) {
    let engine = arguments[1];
    let verdict = |ok: bool| if ok { holds } else { "Counterexample" };
    let mut wrong = Vec::new();
    let plain_cell = cell(BINDERS, false);
    let mapped_cell = cell(BINDERS, true);
    let names = BINDER_TABLE.iter().map(|row| row.0).collect::<Vec<_>>();
    for form in forms {
        let (entry, cell) = match *form {
            "plain" => (PLAIN.to_string(), &plain_cell),
            "indexed" => (INDEXED.to_string(), &plain_cell),
            _ => (mapped(&names), &mapped_cell),
        };
        let files = [("main.tal", entry.as_str()), ("cell.tal", cell.as_str())];
        let jobs = run(&format!("audit4-{engine}-{form}"), &files, arguments);
        for (name, idle, moving) in BINDER_TABLE {
            if *form == "indexed" {
                let (key, want) = match (idle, moving) {
                    (true, true) => (format!("cs.{name}"), holds),
                    (false, _) => (format!("cs[0].{name}"), "Counterexample"),
                    (true, false) => (format!("cs[1].{name}"), "Counterexample"),
                };
                expect(&mut wrong, form, &jobs, key, want);
            } else {
                expect(&mut wrong, form, &jobs, format!("a.{name}"), verdict(idle));
                expect(
                    &mut wrong,
                    form,
                    &jobs,
                    format!("b.{name}"),
                    verdict(moving),
                );
            }
        }
    }
    assert!(wrong.is_empty(), "{arguments:?}:\n{}", wrong.join("\n"));
}

#[test]
fn a_binder_of_a_step_value_makes_its_scope_one_step_formula() {
    assert_binders(
        &["--engine", "native"],
        "Holds",
        &["plain", "indexed", "mapped"],
    );
}

#[test]
fn a_binder_of_a_step_value_makes_its_scope_one_step_formula_on_z3() {
    let test = "a_binder_of_a_step_value_makes_its_scope_one_step_formula_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    let z3 = ["--engine", "symbolic", "--length", "4"];
    assert_binders(&z3, "BoundedHolds", &["plain"]);
}

#[test]
fn a_read_by_name_in_a_bound_value_stays_a_compile_error() {
    let read = "a step invariant cannot be read here";
    let placement = "temporal properties read a step only in";
    let cases = [
        (
            "let-read",
            "temporal bad {
  always {
    eventually {
      let u = up
      u
    }
  }
}",
            read,
        ),
        (
            "domain-read",
            "temporal bad { always { eventually { any k in {if up { 1 } else { 0 }} { k == 0 } } } }",
            read,
        ),
        (
            "condition-read",
            "temporal bad { always { eventually { if up { n' == n } else { False } } } }",
            read,
        ),
        (
            "let-outside",
            "temporal bad {
  let d = n' - n
  always { eventually { d == 0 } }
}",
            placement,
        ),
        (
            "domain-outside",
            "temporal bad { all k in {n' - n} { always { eventually { k == 0 } } } }",
            placement,
        ),
    ];
    for (name, property, message) in cases {
        let cell = cell(&format!("invariant up {{ n' > n }}\n\n{property}\n"), false);
        let name = format!("audit4-error-{name}");
        let text = error(&name, &[("main.tal", PLAIN), ("cell.tal", &cell)]);
        assert!(text.contains(message), "{name}: {text}");
    }
}

const STAR_CELL: &str = "pub state n: Int

init { n = 0 }

pub action go { next { n' = 1 - n } }

pub invariant up { n' > n }

pub temporal often { always { eventually { up } } }

pub temporal idle { always { eventually { n' == n } } }
";

const STAR_MID: &str = "use cell *

invariant mup { n' > n }

temporal mine { always { eventually { up } } }

temporal mine2 { always { eventually { n' == n } } }
";

const STAR_TABLE: [(&str, bool, bool); 6] = [
    ("up", true, false),
    ("mup", true, false),
    ("often", false, true),
    ("mine", false, true),
    ("idle", false, false),
    ("mine2", false, false),
];

fn assert_star(arguments: &[&str], holds: &str) {
    let engine = arguments[1];
    let verdict = |ok: bool| if ok { holds } else { "Counterexample" };
    let mut wrong = Vec::new();
    let named = STAR_MID.replace("use cell *", "use cell { n, go, up, often, idle }");
    let top = "use mid *\n";
    let plain = PLAIN.replace("cell", "mid");
    let chain = PLAIN.replace("cell", "top");
    let forms = [
        ("star", STAR_MID, plain.as_str(), None),
        ("named", named.as_str(), plain.as_str(), None),
        ("chain", STAR_MID, chain.as_str(), Some(top)),
    ];
    for (form, mid, entry, top) in forms {
        let mut files = vec![
            ("main.tal", entry),
            ("mid.tal", mid),
            ("cell.tal", STAR_CELL),
        ];
        files.extend(top.map(|top| ("top.tal", top)));
        let jobs = run(&format!("audit4-star-{engine}-{form}"), &files, arguments);
        for (name, idle, moving) in STAR_TABLE {
            expect(&mut wrong, form, &jobs, format!("a.{name}"), verdict(idle));
            expect(
                &mut wrong,
                form,
                &jobs,
                format!("b.{name}"),
                verdict(moving),
            );
        }
    }
    let indexed = INDEXED.replace("cell", "mid");
    let files = [
        ("main.tal", indexed.as_str()),
        ("mid.tal", STAR_MID),
        ("cell.tal", STAR_CELL),
    ];
    let jobs = run(&format!("audit4-star-{engine}-indexed"), &files, arguments);
    for (name, idle, moving) in STAR_TABLE {
        let (key, want) = match (idle, moving) {
            (true, true) => (format!("cs.{name}"), holds),
            (false, _) => (format!("cs[0].{name}"), "Counterexample"),
            (true, false) => (format!("cs[1].{name}"), "Counterexample"),
        };
        expect(&mut wrong, "indexed", &jobs, key, want);
    }
    assert!(wrong.is_empty(), "{arguments:?}:\n{}", wrong.join("\n"));
}

#[test]
fn a_property_from_a_star_import_has_the_frame_and_the_reading() {
    assert_star(&["--engine", "native"], "Holds");
}

#[test]
fn a_module_that_only_loads_a_file_has_the_frame() {
    let entry = PLAIN.replace("cell", "mid");
    let files = [
        ("main.tal", entry.as_str()),
        ("mid.tal", "use cell *\n"),
        ("cell.tal", STAR_CELL),
    ];
    let jobs = run("audit4-star-alone", &files, &["--engine", "native"]);
    let mut wrong = Vec::new();
    for (name, idle, moving) in [
        ("up", "Holds", "Counterexample"),
        ("often", "Counterexample", "Holds"),
        ("idle", "Counterexample", "Counterexample"),
    ] {
        expect(&mut wrong, "alone", &jobs, format!("a.{name}"), idle);
        expect(&mut wrong, "alone", &jobs, format!("b.{name}"), moving);
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

const REACH_CELL: &str = "pub state n: Int

init { n = 0 }

pub action go { next { n' = 1 - n } }

reach done { n == 1 }
";

const SYMMETRIC: &str = "use cell

type Node {
  A
  B
}

param nodes: Set(Node)

inst cs[i in nodes] = cell()

step { choose i in nodes { cs[i].go } }

invariant low { all i in nodes { cs[i].n <= 1 } }

scenario two { nodes = {A, B} }

spec plain { run two }

spec sym {
  run two
  symmetric nodes
}
";

fn jobs_by_spec(name: &str, files: &[(&str, &str)]) -> (String, Vec<(String, String, String)>) {
    let text = talia(name, files, &["--engine", "native"]);
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&text.stdout),
        String::from_utf8_lossy(&text.stderr)
    );
    let output = talia(name, files, &["--engine", "native", "--json"]);
    let report: serde_json::Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|e| panic!("{name}: {e}: {output:?}"));
    let jobs = report["jobs"]
        .as_array()
        .unwrap_or_else(|| panic!("{name}: {report}"))
        .iter()
        .map(|job| {
            let text = |key: &str| job[key].as_str().unwrap().to_string();
            (text("spec"), text("property"), text("actual"))
        })
        .collect();
    (text, jobs)
}

#[test]
fn a_symmetric_clause_runs_the_indexed_reach_of_its_spec_with_no_reduction() {
    let files = [("main.tal", SYMMETRIC), ("cell.tal", REACH_CELL)];
    let (text, jobs) = jobs_by_spec("audit4-symmetric", &files);
    let job = |spec: &str, property: &str| {
        jobs.iter()
            .find(|job| job.0 == spec && job.1 == property)
            .map(|job| job.2.as_str())
    };
    assert_eq!(job("plain", "cs.done"), Some("Witness"), "{text}");
    assert_eq!(job("plain", "low"), Some("Holds"), "{text}");
    assert_eq!(job("sym", "low"), Some("Holds"), "{text}");
    assert_eq!(job("sym", "cs.done"), Some("Witness"), "{text}");
    assert!(!text.contains("not checked yet"), "{text}");
    assert_eq!(text.matches("witness of cs[A].done").count(), 2, "{text}");
    assert_eq!(text.matches("witness of cs[B].done").count(), 2, "{text}");

    let expects = SYMMETRIC.replace(
        "  symmetric nodes\n",
        "  symmetric nodes\n  expect Witness for cs.done\n",
    );
    let files = [("main.tal", expects.as_str()), ("cell.tal", REACH_CELL)];
    let output = talia("audit4-symmetric-expect", &files, &["--engine", "native"]);
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(output.status.success(), "{text}");
}

const STOP_CELL: &str = "pub state n: Int

init { n = 0 }

pub action inc {
  require n == 0
  next { n' = 1 }
}

reach done { n == 1 }
";

const STOP_ENTRY: &str = "use cell

inst cs[i in 0..2] = cell()

step {
  choose {
    choose i in 0..2 { cs[i].inc }
    next {}
  }
}

spec main {}
";

#[test]
fn stop_at_first_stops_at_the_job_of_an_indexed_reach_not_at_one_index() {
    let files = [("main.tal", STOP_ENTRY), ("cell.tal", STOP_CELL)];
    let arguments = ["--engine", "native", "--stop-at-first"];
    let jobs = run("audit4-stop", &files, &arguments);
    assert_eq!(
        jobs.get("cs.done").map(String::as_str),
        Some("Witness"),
        "{jobs:?}"
    );
    let output = talia("audit4-stop", &files, &arguments);
    let text = String::from_utf8_lossy(&output.stdout).to_string();
    for index in 0..3 {
        assert!(
            text.contains(&format!("witness of cs[{index}].done")),
            "{text}"
        );
    }
    assert!(!text.contains("stopped after cs["), "{text}");
    assert!(text.contains("stopped after cs.done"), "{text}");
}

#[test]
fn the_warning_of_the_cell_alone_shows_each_name_one_time() {
    let cell = "const lim = 2

pub state n: Int

init { n = 0 }

pub action add(k: Int) {
  require n == 0
  next { n' = k }
}

step { choose k in 1..lim { add(k) } }

invariant small { n <= 2 }

spec main { allow Deadlock }
";
    let entry = "use cell

const lim = 5

inst a = cell()

step { choose k in 1..lim { a.add(k) } }

spec main { allow Deadlock }
";
    let files = [("main.tal", entry), ("cell.tal", cell)];
    let output = talia("audit4-alone-names", &files, &["--engine", "native"]);
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        text.contains("a.add is not a step of cell.tal alone: 1..main.lim is outside 1..a.lim;"),
        "{text}"
    );
}

mod tool_tlc {
    use super::*;

    #[test]
    fn a_binder_of_a_step_value_makes_its_scope_one_step_formula_on_tlc() {
        let test = "a_binder_of_a_step_value_makes_its_scope_one_step_formula_on_tlc";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        let tlc = [
            "--engine",
            "tlc",
            "--workers",
            "2",
            "--memory-limit",
            "2667",
        ];
        assert_binders(&tlc, "Holds", &["plain"]);
    }
}
