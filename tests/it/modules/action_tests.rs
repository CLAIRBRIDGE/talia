use super::temporal_reads::run;
use crate::support;
use std::collections::BTreeMap;

const CELL: &str = "pub state n: Int

init { n = 0 }

pub action go { next { n' = 1 - n } }

pub action set(v: Int) { next { n' = v } }

step { go }

invariant ng { !go }

invariant isgo { go }

temporal k2 { always { eventually { !go } } }

temporal k2i { always { eventually { !(n' == 1 - n) } } }

temporal k2n { always { eventually { ng } } }

temporal k3 { eventually { always { go } } }

temporal k3i { eventually { always { n' == 1 - n } } }

temporal k3n { eventually { always { isgo } } }

temporal k5 { always { eventually { go } } }

temporal k6 { eventually { always { !go } } }

temporal s1 { always { eventually { set(1) } } }

temporal s2 { eventually { always { set(1) } } }

temporal s3 { always { eventually { !set(1) } } }

temporal s4 { eventually { always { !set(1) } } }

temporal c1 { always { eventually { if go { n == 0 } else { False } } } }

temporal c2 { eventually { always { if go { True } else { False } } } }

temporal l1 {
  always {
    eventually {
      let g = go
      !g
    }
  }
}

temporal e1 { always { eventually { enabled go } } }

temporal e3 { always { eventually { enabled go && !go } } }

temporal m1 { always { eventually { ng || go } } }

temporal f1 { eventually { always { go == (n >= 0) } } }
";

const TABLE: [(&str, bool, bool, bool); 21] = [
    ("ng", true, false, false),
    ("isgo", true, true, true),
    ("k2", false, false, false),
    ("k2i", false, false, false),
    ("k2n", false, false, false),
    ("k3", true, true, true),
    ("k3i", true, true, true),
    ("k3n", true, true, true),
    ("k5", false, true, false),
    ("k6", true, false, false),
    ("s1", false, true, false),
    ("s2", true, false, false),
    ("s3", false, true, false),
    ("s4", true, false, false),
    ("c1", false, true, false),
    ("c2", true, true, true),
    ("l1", false, false, false),
    ("e1", true, true, true),
    ("e3", false, false, false),
    ("m1", false, true, false),
    ("f1", true, true, true),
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

fn mapped() -> String {
    let checks = |instance: &str| {
        let names = TABLE
            .iter()
            .map(|row| format!("{instance}.{}", row.0))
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
    key: &str,
    want: &str,
) {
    if jobs.get(key).map(String::as_str) != Some(want) {
        wrong.push(format!("{model}: {key} is not {want}: {jobs:?}"));
    }
}

fn assert_table(arguments: &[&str], holds: &str, forms: &[&str]) {
    let engine = arguments[1];
    let verdict = |ok: bool| if ok { holds } else { "Counterexample" };
    let mut wrong = Vec::new();
    for form in forms {
        let entry = match *form {
            "plain" => PLAIN.to_string(),
            "indexed" => INDEXED.to_string(),
            _ => mapped(),
        };
        let files = [("main.tal", entry.as_str()), ("cell.tal", CELL)];
        let jobs = run(&format!("action-{engine}-{form}"), &files, arguments);
        for (name, idle, moving, _) in TABLE {
            if *form == "indexed" {
                let (key, want) = match (idle, moving) {
                    (true, true) => (format!("cs.{name}"), holds),
                    (false, _) => (format!("cs[0].{name}"), "Counterexample"),
                    (true, false) => (format!("cs[1].{name}"), "Counterexample"),
                };
                expect(&mut wrong, form, &jobs, &key, want);
            } else {
                expect(&mut wrong, form, &jobs, &format!("a.{name}"), verdict(idle));
                expect(
                    &mut wrong,
                    form,
                    &jobs,
                    &format!("b.{name}"),
                    verdict(moving),
                );
            }
        }
    }
    assert!(wrong.is_empty(), "{arguments:?}:\n{}", wrong.join("\n"));
}

#[test]
fn a_test_of_an_action_is_a_step_formula_of_the_instance() {
    assert_table(
        &["--engine", "native"],
        "Holds",
        &["plain", "indexed", "mapped"],
    );
}

#[test]
fn a_test_of_an_action_is_a_step_formula_of_the_instance_on_z3() {
    let test = "a_test_of_an_action_is_a_step_formula_of_the_instance_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    let z3 = ["--engine", "symbolic", "--length", "4"];
    assert_table(&z3, "BoundedHolds", &["plain"]);
}

#[test]
fn the_cell_alone_reads_a_test_of_an_action_as_before() {
    let jobs = run("action-alone", &[("main.tal", CELL)], &[]);
    let mut wrong = Vec::new();
    for (name, _, _, alone) in TABLE {
        let want = if alone { "Holds" } else { "Counterexample" };
        expect(&mut wrong, "alone", &jobs, name, want);
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_module_with_only_a_test_of_an_action_has_the_frame() {
    let cell = "pub state n: Int

init { n = 0 }

pub action go { next { n' = 1 - n } }

step { go }

temporal k2 { always { eventually { !go } } }

temporal k3 { eventually { always { go } } }
";
    let files = [("main.tal", PLAIN), ("cell.tal", cell)];
    let jobs = run("action-only", &files, &[]);
    let mut wrong = Vec::new();
    for (key, want) in [
        ("a.k2", "Counterexample"),
        ("a.k3", "Holds"),
        ("b.k2", "Counterexample"),
        ("b.k3", "Holds"),
    ] {
        expect(&mut wrong, "only", &jobs, key, want);
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

const SMALL_CELL: &str = "pub state n: Int

init { n = 0 }

pub action go { next { n' = 1 - n } }

step { go }
";

fn around(step: &str) -> String {
    format!(
        "use outer

inst a = outer()

inst b = outer()

step {{ b.{step} }}

spec main {{ fair b.{step} }}
"
    )
}

#[test]
fn a_test_of_an_action_of_an_inner_instance_has_the_frame_of_the_module() {
    let plain = "use cell

inst c = cell()

pub action ogo { c.go }

step { ogo }

temporal o2 { always { eventually { !c.go } } }

temporal o3 { eventually { always { c.go } } }
";
    let indexed = "use cell

inst ds[j in 0..1] = cell()

pub action ogo { ds[1].go }

step { ogo }

temporal u2 { always { eventually { !ds[1].go } } }

temporal u3 { eventually { always { ds[1].go } } }

temporal u4 { eventually { always { ds[0].go } } }

temporal u5 { always { eventually { any j in 0..1 { ds[j].go } } } }
";
    let mapped = "use cell

pub state x: Int

init { x = 0 }

inst c = cell() maps { n = x }

pub action ogo { next { x' = 1 - x } }

step { ogo }

temporal t2 { always { eventually { !c.go } } }

temporal t3 { eventually { always { c.go } } }
";
    let models: [(&str, &str, &[(&str, bool, bool)]); 3] = [
        ("plain", plain, &[("o2", false, false), ("o3", true, true)]),
        (
            "indexed",
            indexed,
            &[
                ("u2", false, false),
                ("u3", true, true),
                ("u4", true, false),
                ("u5", false, true),
            ],
        ),
        (
            "mapped",
            mapped,
            &[("t2", false, false), ("t3", true, true)],
        ),
    ];
    let entry = around("ogo");
    let verdict = |ok: bool| if ok { "Holds" } else { "Counterexample" };
    let mut wrong = Vec::new();
    for (form, outer, table) in models {
        let files = [
            ("main.tal", entry.as_str()),
            ("outer.tal", outer),
            ("cell.tal", SMALL_CELL),
        ];
        let jobs = run(&format!("action-inner-{form}"), &files, &[]);
        for (name, idle, moving) in table {
            expect(
                &mut wrong,
                form,
                &jobs,
                &format!("a.{name}"),
                verdict(*idle),
            );
            expect(
                &mut wrong,
                form,
                &jobs,
                &format!("b.{name}"),
                verdict(*moving),
            );
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn the_entry_reads_a_test_of_an_action_of_an_instance_over_the_whole_model() {
    let entry = "use cell

inst a = cell()

inst b = cell()

step { b.go }

temporal y2 { always { eventually { !a.go } } }

temporal y3 { eventually { always { a.go } } }

temporal y3i { eventually { always { a.n' == 1 - a.n } } }

temporal y4 { always { eventually { b.go } } }

temporal y5 { eventually { always { b.go } } }

spec main {
  fair b.go
  check y2, y3, y3i, y4, y5
}
";
    let files = [("main.tal", entry), ("cell.tal", SMALL_CELL)];
    let jobs = run("action-entry", &files, &[]);
    let mut wrong = Vec::new();
    for (key, want) in [
        ("y2", "Holds"),
        ("y3", "Counterexample"),
        ("y3i", "Counterexample"),
        ("y4", "Holds"),
        ("y5", "Holds"),
    ] {
        expect(&mut wrong, "entry", &jobs, key, want);
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

mod tool_tlc {
    use super::*;

    #[test]
    fn a_test_of_an_action_is_a_step_formula_of_the_instance_on_tlc() {
        let test = "a_test_of_an_action_is_a_step_formula_of_the_instance_on_tlc";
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
        assert_table(&tlc, "Holds", &["plain"]);
    }
}
