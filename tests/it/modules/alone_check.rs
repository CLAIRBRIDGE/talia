use crate::support;
use std::{collections::BTreeMap, process::Command};

const NATIVE: [&str; 4] = ["--engine", "native", "--workers", "2"];
const TLC: [&str; 6] = [
    "--engine",
    "tlc",
    "--workers",
    "2",
    "--memory-limit",
    "3000",
];
const Z3: [&str; 4] = ["--engine", "symbolic", "--length", "4"];

const KIND: &str = "not_cell_step";

fn engines(test: &str) -> Vec<&'static [&'static str]> {
    let mut engines: Vec<&'static [&'static str]> = vec![&NATIVE];
    if !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        engines.push(&TLC);
    }
    if !support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        engines.push(&Z3);
    }
    engines
}

const CELL: &str = "pub state n: Int

init { n = 0 }

pub action inc {
  require n < 2
  next { n' = n + 1 }
}

pub action reset {
  next { n' = 5 }
}

step { inc }

invariant small { n <= 2 }

spec main {
  allow Deadlock
}
";

const TAIL: &str = "; an invariant that holds for cell.tal alone can fail for a";

fn entry(step: &str) -> String {
    format!(
        "use cell\n\ninst a = cell()\n\nstep {{\n{step}}}\n\nspec main {{\n  allow Deadlock\n}}\n"
    )
}

fn report(name: &str, files: &[(&str, &str)], file: &str, arguments: &[&str]) -> serde_json::Value {
    let folder = crate::support::test_folder("alone_check").join(name);
    std::fs::create_dir_all(&folder).unwrap();
    for (file, text) in files {
        std::fs::write(folder.join(file), text).unwrap();
    }
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(folder.join(file))
        .args(arguments)
        .args(["--json", "--timeout", "120"])
        .output()
        .unwrap();
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{name}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn warnings(report: &serde_json::Value) -> Vec<String> {
    report["warnings"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|warning| warning["kind"] == KIND)
        .map(|warning| warning["message"].as_str().unwrap().to_string())
        .collect()
}

fn verdicts(report: &serde_json::Value) -> BTreeMap<String, String> {
    report["jobs"]
        .as_array()
        .unwrap_or_else(|| panic!("{report}"))
        .iter()
        .filter(|job| job["property"] != "<structural>")
        .map(|job| {
            let actual = job["actual"].as_str().unwrap();
            let property = job["property"].as_str().unwrap();
            let property = match (property.find('['), property.find(']')) {
                (Some(open), Some(close)) => {
                    format!("{}{}", &property[..open], &property[close + 1..])
                }
                _ => property.to_string(),
            };
            (
                property,
                actual.strip_prefix("Bounded").unwrap_or(actual).to_string(),
            )
        })
        .collect()
}

fn assert_model(name: &str, cell: &str, main: &str, expected: &[String], job: &str, verdict: &str) {
    let files = [("main.tal", main), ("cell.tal", cell)];
    let engines = if expected.is_empty() {
        engines(name)
    } else {
        vec![&NATIVE as &[&str]]
    };
    for engine in engines {
        let label = format!("{name}-{}", engine[1]);
        let alone = report(&label, &files, "cell.tal", engine);
        assert_eq!(verdicts(&alone)["small"], "Holds", "{label}: {alone}");
        assert!(warnings(&alone).is_empty(), "{label}: {alone}");
        let composed = report(&label, &files, "main.tal", engine);
        assert_eq!(warnings(&composed), expected, "{label}: {composed}");
        assert_eq!(verdicts(&composed)[job], verdict, "{label}: {composed}");
    }
}

#[test]
fn a_module_with_no_step_and_a_mapped_instance_have_no_warning() {
    let library = CELL
        .replace("step { inc }\n\n", "")
        .replace("\nspec main {\n  allow Deadlock\n}\n", "");
    let main = entry("  choose {\n    a.inc\n    a.reset\n  }\n");
    let files = [("main.tal", main.as_str()), ("cell.tal", library.as_str())];
    let composed = report("no-step", &files, "main.tal", &NATIVE);
    assert!(warnings(&composed).is_empty(), "{composed}");
    assert_eq!(
        verdicts(&composed)["a.small"],
        "Counterexample",
        "{composed}"
    );
    let main = "use cell

state x: Int

init { x = 0 }

inst a = cell() maps { n = x }

action up {
  require x < 2
  next { x' = x + 1 }
}

action jump {
  next { x' = 5 }
}

step {
  choose {
    up
    jump
  }
}

spec main {
  allow Deadlock
}
";
    let files = [("main.tal", main), ("cell.tal", CELL)];
    let composed = report("mapped", &files, "main.tal", &NATIVE);
    assert!(warnings(&composed).is_empty(), "{composed}");
}

#[test]
fn no_warning_does_not_carry_a_reach_over() {
    let cell = "pub state n: Int

init { n = 0 }

pub action inc {
  require n < 3
  next { n' = n + 1 }
}

step { inc }

reach done { n == 1 }

spec main {
  allow Deadlock
}
";
    let main = "use cell

inst a = cell()

state x: Int

init { x = 0 }

step {
  choose {
    action {
      require x == 1
      a.inc
    }
    next { x' = x }
  }
}
";
    let files = [("main.tal", main), ("cell.tal", cell)];
    let alone = report("no-converse", &files, "cell.tal", &NATIVE);
    assert_eq!(verdicts(&alone)["done"], "Witness", "{alone}");
    let composed = report("no-converse", &files, "main.tal", &NATIVE);
    assert!(warnings(&composed).is_empty(), "{composed}");
    assert_eq!(verdicts(&composed)["a.done"], "Unreachable", "{composed}");
}

mod tool_tlc {
    use super::*;

    #[test]
    fn a_nested_instance_has_the_check() {
        let outer = "use cell

inst a = cell()

pub action go {
  a.inc
}

pub action wipe {
  a.reset
}
";
        let entry = |calls: &str| {
            format!(
                "use outer\n\ninst o = outer()\n\nstep {{\n{calls}}}\n\nspec main {{\n  allow Deadlock\n}}\n"
            )
        };
        let text = "o.a.reset is not a step of cell.tal alone: the step block of cell.tal does not run reset; an invariant that holds for cell.tal alone can fail for o.a";
        for (name, calls, expected, verdict) in [
            (
                "nested",
                "  choose {\n    o.go\n    o.wipe\n  }\n",
                vec![text.to_string()],
                "Counterexample",
            ),
            ("nested-clean", "  o.go\n", vec![], "Holds"),
        ] {
            let main = entry(calls);
            let files = [
                ("main.tal", main.as_str()),
                ("outer.tal", outer),
                ("cell.tal", CELL),
            ];
            let engines = if expected.is_empty() {
                engines(name)
            } else {
                vec![&NATIVE as &[&str]]
            };
            for engine in engines {
                let label = format!("{name}-{}", engine[1]);
                let alone = report(&label, &files, "cell.tal", engine);
                assert_eq!(verdicts(&alone)["small"], "Holds", "{label}: {alone}");
                let composed = report(&label, &files, "main.tal", engine);
                assert_eq!(warnings(&composed), expected, "{label}: {composed}");
                assert_eq!(
                    verdicts(&composed)["o.a.small"],
                    verdict,
                    "{label}: {composed}"
                );
                if !expected.is_empty() {
                    let place = composed["warnings"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .find(|warning| warning["kind"] == KIND)
                        .unwrap();
                    let file = place["source"]["file"].as_str().unwrap();
                    assert!(file.starts_with("outer.tal"), "{place}");
                    assert_eq!(place["source"]["line"], 10, "{place}");
                }
            }
        }
    }

    #[test]
    fn a_cell_with_a_param_is_alone_at_the_values_of_the_instance() {
        let cell = "param top: Int

pub state n: Int

init { n = 0 }

pub action go(k: Int) {
  next { n' = k }
}

step {
  choose k in 1..top { go(k) }
}

invariant small { n <= top }

scenario three { top = 3 }
";
        let entry =
            |calls: &str| format!("use cell\n\ninst a = cell(top = 3)\n\nstep {{\n{calls}}}\n");
        let text = "a.go is not a step of cell.tal alone with top = 3: 4 is outside 1..3; an invariant that holds for cell.tal alone with top = 3 can fail for a";
        let main = entry("  choose {\n    a.go(3)\n    a.go(4)\n  }\n");
        assert_model(
            "param",
            cell,
            &main,
            &[text.to_string()],
            "a.small",
            "Counterexample",
        );
        let main = entry("  choose k in 1..3 { a.go(k) }\n");
        assert_model("param-clean", cell, &main, &[], "a.small", "Holds");
    }

    #[test]
    fn a_write_of_a_state_of_an_instance_from_outside_warns() {
        let text = format!(
            "a step of main.tal writes a.n from outside a (first at line 8); Talia cannot show that such a step is a step of cell.tal alone{TAIL}"
        );
        let main =
            entry("  choose {\n    a.inc\n    next { a.n' = 7 }\n    next { a.n' = 9 }\n  }\n");
        assert_model(
            "direct-write",
            CELL,
            &main,
            &[text],
            "a.small",
            "Counterexample",
        );
        let cell = format!("{CELL}\npub update jump(k: Int) {{\n  next {{ n' = k }}\n}}\n");
        let files = [("main.tal", main.as_str()), ("cell.tal", CELL)];
        let composed = report("direct-write-native", &files, "main.tal", &NATIVE);
        let lines = composed["warnings"][0]["places"]
            .as_array()
            .unwrap_or_else(|| panic!("{composed}"))
            .iter()
            .map(|place| place["line"].as_u64().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(lines, [8, 9], "{composed}");
        let text = format!(
            "a step of main.tal applies a.jump (first at line 8); Talia cannot show that such a step is a step of cell.tal alone{TAIL}"
        );
        let main = entry("  choose {\n    a.inc\n    next { jump(a, 9) }\n  }\n");
        assert_model(
            "applied-update",
            &cell,
            &main,
            &[text],
            "a.small",
            "Counterexample",
        );
    }

    #[test]
    fn an_action_inside_another_action_of_the_step_is_not_shown() {
        let cell = CELL.replace(
            "step { inc }",
            "pub action twice {\n  inc\n}\n\nstep { twice }",
        );
        let text = format!(
            "Talia cannot show that a.inc is a step of cell.tal alone: the step block of cell.tal runs inc only inside another action{TAIL}"
        );
        let main = entry("  choose {\n    a.twice\n    a.inc\n  }\n");
        assert_model("inside-action", &cell, &main, &[text], "a.small", "Holds");
        let main = entry("  a.twice\n");
        assert_model("inside-action-clean", &cell, &main, &[], "a.small", "Holds");
    }

    #[test]
    fn a_guard_of_the_step_of_the_cell_warns() {
        let cell = |step: &str, guard: &str| {
            format!(
                "pub state n: Int\n\ninit {{ n = 0 }}\n\npub action inc {{\n{guard}  next {{ n' = n + 1 }}\n}}\n\nstep {{\n{step}  inc\n}}\n\ninvariant small {{ n <= 1 }}\n\nspec main {{\n  allow Deadlock\n}}\n"
            )
        };
        let text = format!(
            "Talia cannot show that a.inc is a step of cell.tal alone: the step block of cell.tal has a `require` of its own{TAIL}"
        );
        let main = entry("  a.inc\n");
        let guarded = cell("  require n < 1\n", "  require n < 5\n");
        assert_model(
            "step-guard",
            &guarded,
            &main,
            &[text],
            "a.small",
            "Counterexample",
        );
        let clean = cell("", "  require n < 1\n");
        assert_model("step-guard-clean", &clean, &main, &[], "a.small", "Holds");
    }

    #[test]
    fn a_call_of_an_action_outside_the_step_of_the_cell_warns() {
        let text = format!(
            "a.reset is not a step of cell.tal alone: the step block of cell.tal does not run reset{TAIL}"
        );
        let main = entry("  choose {\n    a.inc\n    a.reset\n  }\n");
        assert_model(
            "outside-action",
            CELL,
            &main,
            std::slice::from_ref(&text),
            "a.small",
            "Counterexample",
        );
        let folder = crate::support::test_folder("alone_check").join("outside-action-native");
        let human = Command::new(env!("CARGO_BIN_EXE_talia"))
            .arg("check")
            .arg(folder.join("main.tal"))
            .args(NATIVE)
            .output()
            .unwrap();
        let shown = String::from_utf8_lossy(&human.stdout).to_string()
            + &String::from_utf8_lossy(&human.stderr);
        assert!(
            shown.contains(&format!("warning: {text} (main.tal:8)")),
            "{shown}"
        );
        let main = entry("  a.inc\n");
        assert_model("outside-action-clean", CELL, &main, &[], "a.small", "Holds");
    }

    #[test]
    fn an_indexed_instance_has_the_check_at_each_index() {
        let entry = |calls: &str| {
            format!(
                "use cell\n\ninst cs[i in 0..1] = cell()\n\nstep {{\n  choose i in 0..1 {{\n{calls}  }}\n}}\n\nspec main {{\n  allow Deadlock\n}}\n"
            )
        };
        let text = "cs.reset is not a step of cell.tal alone: the step block of cell.tal does not run reset; an invariant that holds for cell.tal alone can fail for cs";
        let main = entry("    choose {\n      cs[i].inc\n      cs[i].reset\n    }\n");
        assert_model(
            "indexed",
            CELL,
            &main,
            &[text.to_string()],
            "cs.small",
            "Counterexample",
        );
        let main = entry("    cs[i].inc\n");
        assert_model("indexed-clean", CELL, &main, &[], "cs.small", "Holds");
    }

    #[test]
    fn a_parameter_value_outside_the_step_of_the_cell_warns() {
        let cell = "pub state n: Int

init { n = 0 }

pub action go(k: Int) {
  next { n' = k }
}

step {
  choose k in 1..2 { go(k) }
}

invariant small { n <= 2 }
";
        let text = format!("a.go is not a step of cell.tal alone: 7 is outside 1..2{TAIL}");
        let main = entry("  choose {\n    a.go(1)\n    a.go(7)\n  }\n");
        assert_model(
            "outside-value",
            cell,
            &main,
            &[text],
            "a.small",
            "Counterexample",
        );
        let text = format!("a.go is not a step of cell.tal alone: 2..3 is outside 1..2{TAIL}");
        let main = entry("  choose k in 2..3 { a.go(k) }\n");
        assert_model(
            "outside-domain",
            cell,
            &main,
            &[text],
            "a.small",
            "Counterexample",
        );
        let main = entry("  choose {\n    a.go(2)\n    choose k in 1..2 { a.go(k) }\n  }\n");
        assert_model("outside-value-clean", cell, &main, &[], "a.small", "Holds");
        let main = "use cell\n\ninst a = cell()\n\nconst top = 2\n\naction pass(v: Int) {\n  a.go(v)\n}\n\nstep {\n  choose v in 1..top { pass(v) }\n}\n".to_string();
        assert_model(
            "outside-value-through",
            cell,
            &main,
            &[],
            "a.small",
            "Holds",
        );
    }

    #[test]
    fn the_calls_of_one_cause_are_one_warning() {
        let cell = format!("{CELL}\npub action wipe {{\n  next {{ n' = 9 }}\n}}\n");
        let text = format!(
            "a.reset (main.tal:8), a.wipe (main.tal:9) are not steps of cell.tal alone: the step block of cell.tal does not run reset, wipe{TAIL}"
        );
        let main = entry("  choose {\n    a.inc\n    a.reset\n    a.wipe\n    a.reset\n  }\n");
        assert_model(
            "one-warning",
            &cell,
            &main,
            &[text],
            "a.small",
            "Counterexample",
        );
        let files = [("main.tal", main.as_str()), ("cell.tal", cell.as_str())];
        let composed = report("one-warning-native", &files, "main.tal", &NATIVE);
        let lines = composed["warnings"][0]["places"]
            .as_array()
            .unwrap_or_else(|| panic!("{composed}"))
            .iter()
            .map(|place| place["line"].as_u64().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(lines, [8, 9, 10], "{composed}");
    }
}
