use super::temporal_reads::run;
use crate::support;
use std::collections::BTreeMap;

pub(super) const TLC: [&str; 6] = [
    "--engine",
    "tlc",
    "--workers",
    "2",
    "--memory-limit",
    "2667",
];
pub(super) const Z3: [&str; 4] = ["--engine", "symbolic", "--length", "4"];

fn flip_properties(binder: &str, suffix: &str) -> String {
    "temporal s1@ { always { eventually { any # in 0..0 { # == n } } } }

temporal s2@ { eventually { always { any # in 0..0 { # != n } } } }

temporal s3@ {
  always {
    eventually {
      let # = n
      # == 0
    }
  }
}

temporal s4@ {
  eventually {
    always {
      let # = n
      # != 0
    }
  }
}

invariant si@ { any # in 0..0 { # != n } }
"
    .replace('#', binder)
    .replace('@', suffix)
}

fn flip_cell() -> String {
    format!(
        "pub state n: Int

init {{ n = 0 }}

pub action go {{ next {{ n' = 1 - n }} }}

step {{ go }}

{}
{}",
        flip_properties("go", ""),
        flip_properties("w", "c")
    )
}

const FLIP: [(&str, bool, bool); 5] = [
    ("s1", true, true),
    ("s2", false, false),
    ("s3", true, true),
    ("s4", false, false),
    ("si", false, false),
];

pub(super) const FLIP_PLAIN: &str = "use cell

inst a = cell()

inst b = cell()

step { b.go }

spec main { fair b.go }
";

pub(super) const FLIP_INDEXED: &str = "use cell

inst cs[i in 0..1] = cell()

step { cs[1].go }

spec main { fair cs[i].go }
";

pub(super) const FLIP_MAPPED: &str = "use cell

state x: Int

state y: Int

init {
  x = 0
  y = 0
}

action flip { next { y' = 1 - y } }

inst a = cell() maps { n = x }

inst b = cell() maps { n = y }

step { flip }

spec main {
  fair flip
  check @
}
";

fn count_properties(action: &str, invariant: &str, suffix: &str) -> String {
    "invariant qf@ { all # in 0..0 { n < 2 + # } }

invariant lt@ {
  let # = 2
  n < #
}

invariant sf@ { {# in {2} | n < #} != {} }

invariant sm@ { {n < # for # in {2}} == {True} }

invariant lf@ { [# in [2] | n < #] != [] }

invariant lm@ { [n < # for # in [2]] == [True] }

invariant mp@ { {# in {2} |-> n < #}[2] }

invariant tp@ { all (#, k) in {(2, 0)} { n < # + k } }

invariant lam@ { apply(fn(#) { n < # }, 2) }

invariant zero@ { any # in 0..0 { n != # } }

invariant uq@ { all $ in 0..0 { n < 2 + $ } }

temporal r1@ { always { eventually { any $ in 0..0 { $ == n } } } }
"
    .replace('#', action)
    .replace('$', invariant)
    .replace('@', suffix)
}

const COUNT_HEAD: &str = "pub state n: Int

init { n = 0 }

pub action inc {
  require n < 2
  next { n' = n + 1 }
}

fn apply(f, x) { f(x) }

step {
  choose {
    inc
    next {}
  }
}

invariant up { n' >= n }
";

fn count_cell() -> String {
    format!(
        "{COUNT_HEAD}\n{}\n{}",
        count_properties("inc", "up", ""),
        count_properties("w", "w", "c")
    )
}

const COUNT: [(&str, bool, bool); 12] = [
    ("qf", true, false),
    ("lt", true, false),
    ("sf", true, false),
    ("sm", true, false),
    ("lf", true, false),
    ("lm", true, false),
    ("mp", true, false),
    ("tp", true, false),
    ("lam", true, false),
    ("zero", false, false),
    ("uq", true, false),
    ("r1", true, false),
];

const COUNT_PLAIN: &str = "use cell

inst a = cell()

inst b = cell()

step {
  choose {
    b.inc
    next {}
  }
}

spec main {}
";

const COUNT_INDEXED: &str = "use cell

inst cs[i in 0..1] = cell()

step {
  choose {
    cs[1].inc
    next {}
  }
}

spec main {}
";

const COUNT_MAPPED: &str = "use cell

state x: Int

state y: Int

init {
  x = 0
  y = 0
}

action bump {
  require y < 2
  next { y' = y + 1 }
}

inst a = cell() maps { n = x }

inst b = cell() maps { n = y }

step {
  choose {
    bump
    next {}
  }
}

spec main {
  check @
}
";

fn checked(entry: &str, table: &[(&str, bool, bool)]) -> String {
    let names = ["a", "b"]
        .iter()
        .flat_map(|instance| {
            table.iter().flat_map(move |row| {
                [
                    format!("{instance}.{}", row.0),
                    format!("{instance}.{}c", row.0),
                ]
            })
        })
        .collect::<Vec<_>>();
    entry.replace('@', &names.join(", "))
}

pub(super) fn expect(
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

pub(super) fn assert_table(
    label: &str,
    cell: &str,
    table: &[(&str, bool, bool)],
    entries: &[(&str, &str)],
    arguments: &[&str],
    holds: &str,
) {
    let engine = arguments[1];
    let verdict = |ok: bool| if ok { holds } else { "Counterexample" };
    let mut wrong = Vec::new();
    for (form, entry) in entries {
        let entry = checked(entry, table);
        let files = [("main.tal", entry.as_str()), ("cell.tal", cell)];
        let jobs = run(&format!("bound-{label}-{engine}-{form}"), &files, arguments);
        for (name, idle, moving) in table {
            for name in [name.to_string(), format!("{name}c")] {
                if *form == "indexed" {
                    let (key, want) = match (idle, moving) {
                        (true, true) => (format!("cs.{name}"), holds),
                        (false, _) => (format!("cs[0].{name}"), "Counterexample"),
                        (true, false) => (format!("cs[1].{name}"), "Counterexample"),
                    };
                    expect(&mut wrong, form, &jobs, &key, want);
                } else {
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
        }
    }
    assert!(wrong.is_empty(), "{arguments:?}:\n{}", wrong.join("\n"));
}

const FLIP_FORMS: [(&str, &str); 3] = [
    ("plain", FLIP_PLAIN),
    ("indexed", FLIP_INDEXED),
    ("mapped", FLIP_MAPPED),
];

const COUNT_FORMS: [(&str, &str); 3] = [
    ("plain", COUNT_PLAIN),
    ("indexed", COUNT_INDEXED),
    ("mapped", COUNT_MAPPED),
];

#[test]
fn a_bound_name_is_no_test_of_the_action_of_that_name() {
    let native = ["--engine", "native"];
    assert_table("flip", &flip_cell(), &FLIP, &FLIP_FORMS, &native, "Holds");
}

#[test]
fn a_state_invariant_with_a_bound_action_name_is_no_step_invariant() {
    let native = ["--engine", "native"];
    assert_table(
        "count",
        &count_cell(),
        &COUNT,
        &COUNT_FORMS,
        &native,
        "Holds",
    );
}

#[test]
fn a_bound_name_is_no_declaration_on_z3() {
    let test = "a_bound_name_is_no_declaration_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    let holds = "BoundedHolds";
    assert_table("flip", &flip_cell(), &FLIP, &FLIP_FORMS[..1], &Z3, holds);
    assert_table(
        "count",
        &count_cell(),
        &COUNT,
        &COUNT_FORMS[..1],
        &Z3,
        holds,
    );
}

#[test]
fn the_cell_alone_reads_a_bound_name_as_its_twin() {
    let cell = format!("{}\nspec main {{}}\n", count_cell());
    let jobs = run("bound-alone", &[("main.tal", cell.as_str())], &[]);
    let mut wrong = Vec::new();
    for (name, _, moving) in COUNT {
        let want = if moving { "Holds" } else { "Counterexample" };
        expect(&mut wrong, "alone", &jobs, name, want);
        expect(&mut wrong, "alone", &jobs, &format!("{name}c"), want);
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_reach_property_reads_a_state_invariant_with_a_bound_action_name() {
    let model = "state n: Int

init { n = 0 }

action inc {
  require n < 2
  next { n' = n + 1 }
}

step {
  choose {
    inc
    next {}
  }
}

invariant si { all inc in 0..0 { n <= 2 + inc } }

reach r { si && n == 2 }

spec main {}
";
    let jobs = run("bound-reach", &[("main.tal", model)], &[]);
    let mut wrong = Vec::new();
    expect(&mut wrong, "reach", &jobs, "si", "Holds");
    expect(&mut wrong, "reach", &jobs, "r", "Witness");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn a_bound_name_is_no_invariant_of_the_owner_that_reads_a_step_invariant() {
    let cell = "pub state n: Int

init { n = 0 }

pub action inc {
  require n < 2
  next { n' = n + 1 }
}

invariant up { n' >= n }
";
    let entry = "use cell

inst a = cell()

inst b = cell()

step {
  choose {
    b.inc
    next {}
  }
}

invariant q { a.up }

temporal t { always { eventually { any q in {True} { q } } } }

temporal tc { always { eventually { any w in {True} { w } } } }

temporal tq { always { eventually { q } } }

spec main {}
";
    let files = [("main.tal", entry), ("cell.tal", cell)];
    let jobs = run("bound-owner", &files, &[]);
    let mut wrong = Vec::new();
    for (key, want) in [
        ("q", "Holds"),
        ("t", "Holds"),
        ("tc", "Holds"),
        ("tq", "Counterexample"),
    ] {
        expect(&mut wrong, "owner", &jobs, key, want);
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

mod tool_tlc {
    use super::*;

    #[test]
    fn a_bound_name_is_no_declaration_on_tlc() {
        let test = "a_bound_name_is_no_declaration_on_tlc";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        assert_table("flip", &flip_cell(), &FLIP, &FLIP_FORMS[..1], &TLC, "Holds");
        assert_table(
            "count",
            &count_cell(),
            &COUNT,
            &COUNT_FORMS[..1],
            &TLC,
            "Holds",
        );
    }

    #[test]
    fn a_binder_with_a_name_of_a_formula_does_not_change_the_verdict() {
        let cell = "pub state m: Int

init { m = 0 }

pub action go {
  next { m' = m + 1 }
}

invariant up { m' > m }
";
        let entry = "use cell

state k: Int

init { k = 0 }

inst a = cell()

action tick {
  require k < 1
  next { k' = k + 1 }
}

step {
  choose {
    tick
    next {}
  }
}

invariant qa { a.up && k <= 1 }

invariant ek { any k in 0..0 { !qa } }

invariant ew { any w in 0..0 { !qa } }

invariant lk {
  let k = 5
  !qa
}

invariant lw {
  let w = 5
  !qa
}

temporal tk { always { eventually { any k in 0..0 { qa } } } }

temporal tw { always { eventually { any w in 0..0 { qa } } } }

spec main {}
";
        let files = [("main.tal", entry), ("cell.tal", cell)];
        let native = ["--engine", "native", "--workers", "2"];
        let mut engines: Vec<(&str, &[&str])> = vec![("native", &native)];
        let test = "a_binder_with_a_name_of_a_formula_does_not_change_the_verdict";
        if !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            engines.push(("tlc", &TLC));
        }
        if !support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
            engines.push(("z3", &Z3));
        }
        let mut wrong = Vec::new();
        for (engine, arguments) in engines {
            let jobs = run(&format!("bound-capture-{engine}"), &files, arguments);
            for (bound, twin) in [("ek", "ew"), ("lk", "lw"), ("tk", "tw")] {
                if !jobs.contains_key(bound) || jobs.get(bound) != jobs.get(twin) {
                    wrong.push(format!("{engine}: {bound} is not {twin}: {jobs:?}"));
                }
            }
            if engine == "native" {
                for (key, want) in [
                    ("qa", "Holds"),
                    ("ek", "Holds"),
                    ("lk", "Holds"),
                    ("tk", "Counterexample"),
                ] {
                    expect(&mut wrong, engine, &jobs, key, want);
                }
            }
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }
}
