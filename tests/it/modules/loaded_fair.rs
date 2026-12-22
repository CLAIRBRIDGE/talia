use super::temporal_reads::{run, talia};
use crate::support;
use std::collections::BTreeMap;

const ENTRY: &str = "use mid

state x: Int

init { x = 0 }

action up {
  require x == 0
  next { x' = 1 }
}

inst a = mid() maps { n = x }

step {
  choose {
    up
    next {}
  }
}

spec main { refines a }
";

const BODY: &str = "pub state n: Int

init { n = 0 }

pub action go {
  require n == 0
  next { n' = 1 }
}

step {
  choose {
    go
    next {}
  }
}
";

const PUT: &str = "pub state n: Int

init { n = 0 }

pub action put(v: Int) {
  require n == 0
  require v == 1
  next { n' = v }
}

step {
  choose {
    choose v in 0..1 { put(v) }
    next {}
  }
}
";

fn forms() -> Vec<(&'static str, Vec<(&'static str, String)>, String)> {
    let spec = |body: &str, fair: &str| format!("{body}\nspec main {{ {fair} }}\n");
    let star = "use base *\n".to_string();
    vec![
        (
            "spec-in-base",
            vec![
                ("mid.tal", star.clone()),
                ("base.tal", spec(BODY, "fair go")),
            ],
            spec(BODY, "fair go"),
        ),
        (
            "spec-in-mid",
            vec![
                ("mid.tal", format!("{star}\nspec main {{ fair go }}\n")),
                ("base.tal", BODY.to_string()),
            ],
            spec(BODY, "fair go"),
        ),
        (
            "values",
            vec![
                ("mid.tal", star.clone()),
                ("base.tal", spec(PUT, "fair put")),
            ],
            spec(PUT, "fair put"),
        ),
        (
            "argument",
            vec![
                ("mid.tal", star.clone()),
                ("base.tal", spec(PUT, "fair put(1)")),
            ],
            spec(PUT, "fair put(1)"),
        ),
    ]
}

fn assert_forms(arguments: &[&str], holds: &str) {
    let engine = arguments[1];
    let want = BTreeMap::from([
        ("a".to_string(), holds.to_string()),
        ("a.fairness".to_string(), "Counterexample".to_string()),
    ]);
    let mut wrong = Vec::new();
    for (form, split, one) in forms() {
        let mut split_files = vec![("main.tal", ENTRY)];
        split_files.extend(split.iter().map(|(file, text)| (*file, text.as_str())));
        let one_files = [("main.tal", ENTRY), ("mid.tal", one.as_str())];
        let split_name = format!("loaded-fair-{engine}-{form}-split");
        let one_name = format!("loaded-fair-{engine}-{form}-one");
        let split_jobs = run(&split_name, &split_files, arguments);
        let one_jobs = run(&one_name, &one_files, arguments);
        if split_jobs != want {
            wrong.push(format!("{form}: split: {split_jobs:?}"));
        }
        if one_jobs != want {
            wrong.push(format!("{form}: one file: {one_jobs:?}"));
        }
        let output = talia(
            &split_name,
            &split_files,
            &[arguments, &["--timeout", "120"]].concat(),
        );
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        if text.contains("__") || text.contains("refinement_fair") {
            wrong.push(format!("{form}: the report shows a generated name: {text}"));
        }
    }
    assert!(wrong.is_empty(), "{arguments:?}:\n{}", wrong.join("\n"));
}

#[test]
fn a_fair_clause_on_an_action_of_a_loaded_file_under_maps() {
    assert_forms(&["--engine", "native"], "Holds");
}

mod tool_tlc {
    use super::*;

    #[test]
    fn a_fair_clause_on_an_action_of_a_loaded_file_under_maps_on_tlc() {
        let test = "a_fair_clause_on_an_action_of_a_loaded_file_under_maps_on_tlc";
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
        assert_forms(&tlc, "Holds");
    }
}
