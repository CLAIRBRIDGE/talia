use super::temporal_reads::{error, run};
use crate::support;

const MESSAGE: &str = "a step invariant cannot be read here";

const CELL: &str = "pub state n: Int

init { n = 0 }

pub action go {
  next { n' = 1 - n }
}

pub invariant up { n' > n }
";

const MAPPED_CELL: &str = "pub state n: Int

init { n = 0 }

pub action go {
  next { n' = 1 - n }
}

pub invariant up { n' > n }

step { go }
";

const OUTER: &str = "use cell

inst c = cell()

pub action go { c.go }
";

fn entry(properties: &str) -> String {
    format!(
        "use cell

inst a = cell()

inst b = cell()

inst cs[i in 0..1] = cell()

step {{
  choose {{
    b.go
    cs[1].go
  }}
}}

invariant q {{ a.up }}

{properties}
spec main {{
  fair b.go
  fair cs[i].go
}}
"
    )
}

#[test]
fn a_formula_of_the_owner_at_a_place_with_no_sign_is_a_compile_error() {
    let cases = [
        (
            "condition",
            "temporal bad { always { eventually { if q { True } else { False } } } }\n",
        ),
        (
            "condition-always",
            "temporal bad { eventually { always { if q { False } else { True } } } }\n",
        ),
        (
            "tuple",
            "temporal bad { always { eventually { (q, 1) == (True, 1) } } }\n",
        ),
        (
            "member",
            "temporal bad { always { eventually { q in {True} } } }\n",
        ),
        (
            "domain",
            "temporal bad { always { eventually { any k in {q} { k } } } }\n",
        ),
        (
            "let",
            "temporal bad {
  always {
    eventually {
      let x = q
      x
    }
  }
}
",
        ),
        (
            "case",
            "temporal bad {
  always {
    eventually {
      case q {
        True  -> True
        False -> False
      }
    }
  }
}
",
        ),
        (
            "index",
            "temporal bad { always { eventually { cs[if q { 0 } else { 1 }].up } } }\n",
        ),
        (
            "chain",
            "invariant r { q }

temporal bad { always { eventually { if r { True } else { False } } } }
",
        ),
        (
            "body",
            "invariant r { if q { True } else { False } }

temporal bad { always { eventually { r } } }
",
        ),
        (
            "indexed",
            "invariant zero { all i in 0..0 { cs[i].up } }

temporal bad { always { eventually { if zero { True } else { False } } } }
",
        ),
    ];
    for (name, properties) in cases {
        let files = [("main.tal", entry(properties)), ("cell.tal", CELL.into())];
        let files = files.each_ref().map(|(file, text)| (*file, text.as_str()));
        let text = error(&format!("formula-{name}"), &files);
        assert!(
            text.contains(MESSAGE) && text.contains("main.tal:"),
            "{name}: {text}"
        );
    }
}

#[test]
fn a_formula_over_each_form_of_instance_at_a_place_with_no_sign_is_a_compile_error() {
    let bad = "temporal bad { always { eventually { if q { True } else { False } } } }";
    let mapped = format!(
        "use cell

state x: Int

state y: Int

init {{
  x = 0
  y = 0
}}

action flip {{
  next {{ y' = 1 - y }}
}}

inst a = cell() maps {{ n = x }}

inst b = cell() maps {{ n = y }}

step {{ flip }}

invariant q {{ a.up }}

{bad}

spec main {{
  fair flip
}}
"
    );
    let text = error(
        "formula-mapped",
        &[("main.tal", &mapped), ("cell.tal", MAPPED_CELL)],
    );
    assert!(text.contains(MESSAGE), "mapped: {text}");
    let nested = format!(
        "use outer

inst o = outer()

inst p = outer()

step {{ p.go }}

invariant q {{ o.c.up }}

{bad}

spec main {{
  fair p.go
}}
"
    );
    let text = error(
        "formula-nested",
        &[
            ("main.tal", &nested),
            ("outer.tal", OUTER),
            ("cell.tal", CELL),
        ],
    );
    assert!(text.contains(MESSAGE), "nested: {text}");
    let library = "use cell

inst a = cell()

inst b = cell()

pub action move { b.go }

pub invariant q { a.up }
";
    let loaded = format!(
        "use lib *

step {{ move }}

{bad}

spec main {{
  fair move
}}
"
    );
    let text = error(
        "formula-loaded",
        &[
            ("main.tal", &loaded),
            ("lib.tal", library),
            ("cell.tal", CELL),
        ],
    );
    assert!(text.contains(MESSAGE), "loaded: {text}");
}

const PLAIN: &str = "use cell

inst a = cell()

inst b = cell()

step { b.go }

invariant qa { a.up }

invariant qb { b.up }

invariant ra { qa }

invariant rb { qb }

invariant wa { qa == True }

invariant wb { qb == True }

invariant ea { qa == False }

invariant eb { qb == False }

temporal a_plain { always { eventually { qa } } }

temporal b_plain { always { eventually { qb } } }

temporal a_same { always { eventually { qa == True } } }

temporal b_same { always { eventually { qb == True } } }

temporal a_other { always { eventually { qa != False } } }

temporal b_other { always { eventually { qb != False } } }

temporal a_both { always { eventually { qa <=> True } } }

temporal b_both { always { eventually { qb <=> True } } }

temporal a_chain { always { eventually { ra == True } } }

temporal b_chain { always { eventually { rb == True } } }

temporal a_inner { always { eventually { wa } } }

temporal b_inner { always { eventually { wb } } }

temporal a_rises { eventually { always { qa == True } } }

temporal b_rises { eventually { always { qb == True } } }

spec main {
  fair b.go
}
";

const PLAIN_TABLE: [(&str, bool); 22] = [
    ("qa", true),
    ("qb", false),
    ("ra", true),
    ("rb", false),
    ("wa", true),
    ("wb", false),
    ("ea", true),
    ("eb", false),
    ("a_plain", false),
    ("b_plain", true),
    ("a_same", false),
    ("b_same", true),
    ("a_other", false),
    ("b_other", true),
    ("a_both", false),
    ("b_both", true),
    ("a_chain", false),
    ("b_chain", true),
    ("a_inner", false),
    ("b_inner", true),
    ("a_rises", true),
    ("b_rises", false),
];

const FORMS: &str = "use cell
use outer

inst cs[i in 0..1] = cell()

inst o = outer()

inst p = outer()

step {
  choose {
    cs[1].go
    p.go
  }
}

invariant zero { cs[0].up }

invariant one { cs[1].up }

invariant far { o.c.up }

invariant near { p.c.up }

temporal zero_same { always { eventually { zero == True } } }

temporal one_same { always { eventually { one == True } } }

temporal far_same { always { eventually { far == True } } }

temporal near_same { always { eventually { near == True } } }

spec main {
  fair cs[i].go
  fair p.go
}
";

const FORMS_TABLE: [(&str, bool); 4] = [
    ("zero_same", false),
    ("one_same", true),
    ("far_same", false),
    ("near_same", true),
];

const MAPPED: &str = "use cell

state x: Int

state y: Int

init {
  x = 0
  y = 0
}

action flip {
  next { y' = 1 - y }
}

inst a = cell() maps { n = x }

inst b = cell() maps { n = y }

step { flip }

invariant qa { a.up }

invariant qb { b.up }

temporal a_same { always { eventually { qa == True } } }

temporal b_same { always { eventually { qb == True } } }

spec main {
  fair flip
}
";

const MAPPED_TABLE: [(&str, bool); 2] = [("a_same", false), ("b_same", true)];

const MODULE: &str = "use cell

pub state x: Int

init { x = 0 }

inst c = cell()

pub action go { c.go }

pub action tick {
  next { x' = 1 - x }
}

invariant q { c.up }

temporal plain { always { eventually { q } } }

temporal same { always { eventually { q == True } } }
";

const MODULE_ENTRY: &str = "use outer

inst o = outer()

inst p = outer()

step {
  choose {
    o.tick
    p.go
  }
}

spec main {
  fair o.tick
  fair p.go
}
";

const MODULE_TABLE: [(&str, bool); 4] = [
    ("o.plain", false),
    ("o.same", false),
    ("p.plain", true),
    ("p.same", true),
];

fn assert_comparisons(arguments: &[&str]) {
    let engine = arguments[1];
    let models: [(&str, Vec<(&str, &str)>, &[(&str, bool)]); 4] = [
        (
            "plain",
            vec![("main.tal", PLAIN), ("cell.tal", CELL)],
            &PLAIN_TABLE,
        ),
        (
            "forms",
            vec![
                ("main.tal", FORMS),
                ("outer.tal", OUTER),
                ("cell.tal", CELL),
            ],
            &FORMS_TABLE,
        ),
        (
            "mapped",
            vec![("main.tal", MAPPED), ("cell.tal", MAPPED_CELL)],
            &MAPPED_TABLE,
        ),
        (
            "module",
            vec![
                ("main.tal", MODULE_ENTRY),
                ("outer.tal", MODULE),
                ("cell.tal", CELL),
            ],
            &MODULE_TABLE,
        ),
    ];
    let mut wrong = Vec::new();
    for (name, files, table) in models {
        let jobs = run(&format!("formula-{engine}-{name}"), &files, arguments);
        for (property, holds) in table {
            let want = if *holds { "Holds" } else { "Counterexample" };
            if jobs.get(*property).map(String::as_str) != Some(want) {
                wrong.push(format!("{name}: {property} is not {want}: {jobs:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{arguments:?}:\n{}", wrong.join("\n"));
}

#[test]
fn a_formula_of_the_owner_under_a_comparison_has_the_reading_of_both_signs_on_native() {
    assert_comparisons(&["--engine", "native", "--workers", "2"]);
}

mod tool_tlc {
    use super::*;

    #[test]
    fn a_formula_of_the_owner_under_a_comparison_has_the_reading_of_both_signs_on_tlc() {
        let test = "a_formula_of_the_owner_under_a_comparison_has_the_reading_of_both_signs_on_tlc";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        assert_comparisons(&[
            "--engine",
            "tlc",
            "--workers",
            "2",
            "--memory-limit",
            "2667",
        ]);
    }
}
