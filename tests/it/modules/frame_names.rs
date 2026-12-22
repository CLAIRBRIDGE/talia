use super::bound_names::{FLIP_INDEXED, FLIP_MAPPED, FLIP_PLAIN, TLC, Z3, assert_table, expect};
use super::temporal_reads::{error, run, talia};
use crate::support;

fn frame_properties(binder: &str, suffix: &str) -> String {
    "temporal k1@ { always { eventually { any # in 0..0 { go } } } }

temporal k2@ { always { eventually { any # in 0..0 { mv } } } }

temporal k3@ { eventually { always { all # in 0..0 { !go } } } }

temporal k4@ {
  always {
    eventually {
      let # = 0
      go
    }
  }
}

temporal c1@ {
  always {
    eventually {
      case Used(k: 0) {
        Used(k: #) -> go
        Spare      -> False
      }
    }
  }
}

temporal c3@ {
  eventually {
    always {
      case Used(k: 0) {
        Used(k: #) -> !go
        Spare      -> True
      }
    }
  }
}

temporal q1@ { always { eventually { any Used(k: #) in {Used(k: 0)} { mv } } } }

temporal t1@ { always { eventually { any (#, k) in {(0, 0)} { go } } } }

temporal z1@ { always { eventually { any # in 0..0 { n' == 1 } } } }

invariant z2@ { all # in 5..5 { n' != # } }
"
    .replace('#', binder)
    .replace('@', suffix)
}

fn frame_cell() -> String {
    format!(
        "pub state n: Int

init {{ n = 0 }}

pub action go {{ next {{ n' = 1 - n }} }}

step {{ go }}

invariant mv {{ n' != n }}

type Slot {{
  Used(k: Int)
  Spare
}}

{}
{}",
        frame_properties("n", ""),
        frame_properties("w", "c")
    )
}

const FRAME: [(&str, bool, bool); 10] = [
    ("k1", false, true),
    ("k2", false, true),
    ("k3", true, false),
    ("k4", false, true),
    ("c1", false, true),
    ("c3", true, false),
    ("q1", false, true),
    ("t1", false, true),
    ("z1", false, true),
    ("z2", true, true),
];

const FRAME_FORMS: [(&str, &str); 3] = [
    ("plain", FLIP_PLAIN),
    ("indexed", FLIP_INDEXED),
    ("mapped", FLIP_MAPPED),
];

#[test]
fn a_binder_named_like_a_state_does_not_take_the_frame() {
    let native = ["--engine", "native"];
    assert_table(
        "frame",
        &frame_cell(),
        &FRAME,
        &FRAME_FORMS,
        &native,
        "Holds",
    );
}

#[test]
fn a_binder_named_like_a_state_does_not_take_the_frame_on_z3() {
    let test = "a_binder_named_like_a_state_does_not_take_the_frame_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    let (cell, forms) = (frame_cell(), &FRAME_FORMS[..1]);
    assert_table("frame", &cell, &FRAME, forms, &Z3, "BoundedHolds");
}

const STEP_CELL: &str = "pub state n: Int

init { n = 0 }

pub action inc {
  require n < 2
  next { n' = n + 1 }
}

pub action line {
  choose inc in 1..1 { inc }
}

step {
  choose {
    line
    next {}
  }
}

invariant en2 { all inc in 0..0 { enabled inc } }

invariant en2c { all w in 0..0 { enabled inc } }
";

const STEP_PLAIN: &str = "use cell

inst a = cell()

inst b = cell()

step {
  choose {
    b.line
    next {}
  }
}

spec main {}
";

const STEP_INDEXED: &str = "use cell

inst cs[i in 0..1] = cell()

step {
  choose {
    cs[1].line
    next {}
  }
}

spec main {}
";

#[test]
fn a_step_line_and_enabled_read_the_action_under_a_binder_of_its_name() {
    let alone = format!("{STEP_CELL}\nspec main {{}}\n");
    let jobs = run("frame-step-alone", &[("main.tal", alone.as_str())], &[]);
    let mut wrong = Vec::new();
    expect(&mut wrong, "alone", &jobs, "en2", "Counterexample");
    expect(&mut wrong, "alone", &jobs, "en2c", "Counterexample");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    let forms = [("plain", STEP_PLAIN), ("indexed", STEP_INDEXED)];
    let table = [("en2", true, false)];
    let native = ["--engine", "native"];
    assert_table("step", STEP_CELL, &table, &forms, &native, "Holds");
}

const WRITE_CELL: &str = "pub state n: Int

init { n = 0 }

pub action set(n: Int) {
  require n == 1
  next { n' = n }
}

pub action pick {
  choose n in 1..1 {
    next { n' = n }
  }
}

invariant low { n < 1 }
";

fn write_entry(step: &str) -> String {
    format!(
        "use cell\n\ninst a = cell()\n\ninst b = cell()\n\nstep {{ {step} }}\n\nspec main {{}}\n"
    )
}

#[test]
fn a_write_target_is_the_state_and_the_trace_shows_the_authored_binder() {
    for (label, step, call, arguments) in [
        ("pick", "b.pick", "b.pick", vec!["n"]),
        (
            "set",
            "choose k in 1..1 { b.set(k) }",
            "b.set(1)",
            vec!["n", "k"],
        ),
    ] {
        let entry = write_entry(step);
        let files = [("main.tal", entry.as_str()), ("cell.tal", WRITE_CELL)];
        let name = format!("frame-write-{label}");
        let output = talia(&name, &files, &["--json", "--timeout", "120"]);
        let json = String::from_utf8_lossy(&output.stdout).to_string();
        assert!(!json.contains("$local_"), "{label}: {json}");
        let report: serde_json::Value = serde_json::from_str(&json).unwrap();
        let jobs = report["jobs"].as_array().unwrap();
        let job = |property: &str| {
            jobs.iter()
                .find(|job| job["property"] == property)
                .unwrap_or_else(|| panic!("{label}: no job {property}: {json}"))
        };
        assert_eq!(job("a.low")["actual"], "Holds", "{label}: {json}");
        assert_eq!(job("b.low")["actual"], "Counterexample", "{label}: {json}");
        let action = &job("b.low")["trace"]["steps"][1]["action"];
        assert_eq!(action["call"], call, "{label}: {json}");
        let names = action["arguments"]
            .as_array()
            .unwrap()
            .iter()
            .map(|argument| argument["name"].as_str().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(names, arguments, "{label}: {json}");
        let output = talia(&name, &files, &[]);
        let text = String::from_utf8_lossy(&output.stdout).to_string();
        assert!(text.contains(&format!("1 {call} (")), "{label}: {text}");
        assert!(text.contains("b.n: 0 → 1"), "{label}: {text}");
        assert!(!text.contains("$local_"), "{label}: {text}");
    }
}

#[test]
fn an_error_names_the_authored_binder() {
    let cell = "pub state n: Int

init { n = 0 }

invariant d { all n in 0..0 { any n in 0..0 { n == 0 } } }
";
    let entry = "use cell\n\ninst a = cell()\n\nstep { next {} }\n\nspec main {}\n";
    let text = error("frame-error", &[("main.tal", entry), ("cell.tal", cell)]);
    assert!(text.contains("duplicate local binding n\n"), "{text}");
    assert!(!text.contains("$local_"), "{text}");
}

#[test]
fn a_binder_of_a_module_around_an_instance_does_not_take_the_frame() {
    let cell = "pub state n: Int

init { n = 0 }

pub action go { next { n' = 1 - n } }

step { go }

invariant mv { n' != n }
";
    let outer = "use cell

pub state m: Int

init { m = 0 }

inst c = cell()

pub action tick { next { m' = 1 - m } }

step { tick }

temporal o1 { always { eventually { any m in 0..0 { tick } } } }

temporal o1c { always { eventually { any w in 0..0 { tick } } } }

temporal o3 { eventually { always { all m in 0..0 { !tick } } } }

temporal o3c { eventually { always { all w in 0..0 { !tick } } } }

invariant q { c.mv || m == 1 }

temporal o5 { eventually { always { all m in {1} { !q } } } }

temporal o5c { eventually { always { all w in {1} { !q } } } }
";
    let entry = "use outer

inst a = outer()

inst b = outer()

step { b.tick }

spec main { fair b.tick }
";
    let files = [
        ("main.tal", entry),
        ("outer.tal", outer),
        ("cell.tal", cell),
    ];
    let jobs = run("frame-outer", &files, &[]);
    let mut wrong = Vec::new();
    for (name, idle, moving) in [
        ("o1", false, true),
        ("o3", true, false),
        ("o5", true, false),
    ] {
        for name in [name.to_string(), format!("{name}c")] {
            for (instance, holds) in [("a", idle), ("b", moving)] {
                let want = if holds { "Holds" } else { "Counterexample" };
                expect(
                    &mut wrong,
                    "outer",
                    &jobs,
                    &format!("{instance}.{name}"),
                    want,
                );
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

mod tool_tlc {
    use super::*;

    #[test]
    fn a_binder_named_like_a_state_does_not_take_the_frame_on_tlc() {
        let test = "a_binder_named_like_a_state_does_not_take_the_frame_on_tlc";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        let (cell, forms) = (frame_cell(), &FRAME_FORMS[..1]);
        assert_table("frame", &cell, &FRAME, forms, &TLC, "Holds");
    }
}
