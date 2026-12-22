use super::second_audit::{NATIVE, TLC, Z3, talia};

fn native_and_tlc(test: &str) -> [&'static [&'static str]; 2] {
    talia::test_tools::require_tool("Java/TLC", talia::trace::discover(), test);
    [&NATIVE, &TLC]
}

const CELL: &str = "pub state n: Int

init { n = 0 }

pub action inc {
  require n < 2
  next { n' = n + 1 }
}

pub action add(k: Int) {
  require n < 2 && k == 2
  next { n' = n + k }
}

pub action reset {
  require n >= 2
  next { n' = 0 }
}

temporal p3 { eventually { n >= 4 } }
";

const INDEXED: &str = "use cell

inst cs[i in 0..0] = cell()

step {
  choose {
    choose i in 0..0 { cs[i].inc }
    choose i in 0..0 { cs[i].reset }
    next {}
  }
}

spec main {
  fair cs[i].reset
}
";

const OUTER: &str = "use cell

inst b = cell()
";

const NESTED: &str = "use outer

inst os[i in 0..0] = outer()

step {
  choose {
    choose i in 0..0 { os[i].b.inc }
    choose i in 0..0 { os[i].b.reset }
    next {}
  }
}

spec main {
  fair os[i].b.reset
}
";

const PLAIN: &str = "use cell

inst a = cell()

step {
  choose {
    a.add(2)
    a.reset
    next {}
  }
}

spec main {
  fair a.reset
}
";

fn clash() -> String {
    INDEXED
        .replace("[i in", "[n in")
        .replace("choose i in", "choose n in")
        .replace("cs[i]", "cs[n]")
}

fn reports(name: &str, files: &[(&str, &str)], arguments: &[&str]) -> (String, serde_json::Value) {
    let name = format!("diagnosis-{}-{name}", arguments[1]);
    let text = talia(&name, files, arguments);
    let mut with_json = arguments.to_vec();
    with_json.push("--json");
    let json = talia(&name, files, &with_json);
    let report = serde_json::from_slice(&json.stdout)
        .unwrap_or_else(|e| panic!("{name}: {e}: {}", String::from_utf8_lossy(&json.stderr)));
    (String::from_utf8_lossy(&text.stdout).into_owned(), report)
}

fn loop_actions(report: &serde_json::Value) -> Vec<String> {
    let job = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["actual"] == "Counterexample")
        .unwrap_or_else(|| panic!("{report}"));
    job["diagnosis"]["loop_actions"]
        .as_array()
        .unwrap_or_else(|| panic!("{report}"))
        .iter()
        .map(|action| action.as_str().unwrap().to_string())
        .filter(|action| action != "step")
        .collect()
}

const BINDER: &str = "use cell

inst a = cell()

step {
  choose {
    choose g in 0..1 { a.inc }
    a.reset
    next {}
  }
}

spec main {
  fair a.reset
}
";

mod tool_tlc {
    use super::*;

    #[test]
    fn the_loop_of_a_diagnosis_names_actions_as_the_trace() {
        let test = "the_loop_of_a_diagnosis_names_actions_as_the_trace";
        let clash = clash();
        let models: [(&str, Vec<(&str, &str)>, [&str; 2]); 4] = [
            (
                "indexed",
                vec![("main.tal", INDEXED), ("cell.tal", CELL)],
                ["cs[0].inc", "cs[0].reset"],
            ),
            (
                "clash",
                vec![("main.tal", clash.as_str()), ("cell.tal", CELL)],
                ["cs[0].inc", "cs[0].reset"],
            ),
            (
                "nested",
                vec![
                    ("main.tal", NESTED),
                    ("outer.tal", OUTER),
                    ("cell.tal", CELL),
                ],
                ["os[0].b.inc", "os[0].b.reset"],
            ),
            (
                "plain",
                vec![("main.tal", PLAIN), ("cell.tal", CELL)],
                ["a.add(2)", "a.reset"],
            ),
        ];
        for arguments in native_and_tlc(test) {
            for (name, files, expected) in &models {
                let (text, report) = reports(name, files, arguments);
                assert_eq!(loop_actions(&report), expected, "{name}: {report}");
                let line = format!("the repeating loop takes {}", expected.join(", "));
                assert!(text.contains(&line), "{name}: {text}");
                for shown in [&text, &report.to_string()] {
                    assert!(!shown.contains("__"), "{name}: {shown}");
                    assert!(!shown.contains("$index"), "{name}: {shown}");
                    for step in expected {
                        assert!(shown.contains(step), "{name}: no {step} in {shown}");
                    }
                }
            }
        }
    }

    #[test]
    fn a_hint_never_names_an_action_that_the_loop_takes() {
        let test = "a_hint_never_names_an_action_that_the_loop_takes";
        let clash = clash();
        let models: [(&str, Vec<(&str, &str)>, [&str; 2]); 3] = [
            (
                "hint-indexed",
                vec![("main.tal", INDEXED), ("cell.tal", CELL)],
                ["cs[0].inc", "cs[0].reset"],
            ),
            (
                "hint-clash",
                vec![("main.tal", clash.as_str()), ("cell.tal", CELL)],
                ["cs[0].inc", "cs[0].reset"],
            ),
            (
                "hint-binder",
                vec![("main.tal", BINDER), ("cell.tal", CELL)],
                ["a.inc", "a.reset"],
            ),
        ];
        for arguments in native_and_tlc(test) {
            for (name, files, expected) in &models {
                let (text, report) = reports(name, files, arguments);
                assert_eq!(loop_actions(&report), expected, "{name}: {report}");
                assert!(!text.contains("never happens"), "{name}: {text}");
                let job = report["jobs"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|job| job["actual"] == "Counterexample")
                    .unwrap();
                assert_eq!(
                    job["diagnosis"]["actions"].as_array().map(Vec::len),
                    Some(0),
                    "{name}: {report}"
                );
                assert_eq!(
                    job["diagnosis"]["kind"], "no_fairness_gap",
                    "{name}: {report}"
                );
            }
        }
    }

    #[test]
    fn a_hint_gives_no_advice_for_one_value_of_a_choose_of_an_action_in_the_loop() {
        let test = "a_hint_gives_no_advice_for_one_value_of_a_choose_of_an_action_in_the_loop";
        let cell = "pub state n: Int

init { n = 0 }

pub action pick {
  choose k in 1..2 {
    require n < 2
    next { n' = n + k }
  }
}

pub action reset {
  require n >= 2
  next { n' = 0 }
}

temporal p3 { eventually { n >= 4 } }
";
        let entry = |fairness: &str| {
            format!(
                "use cell

inst a = cell()

step {{
  choose {{
    a.pick
    a.reset
  }}
}}

spec main {{{fairness}}}
"
            )
        };
        let weak = entry(" fair a.reset ");
        let strong = entry("\n  fair a.reset\n  strong fair a.pick\n");
        let alone = format!(
            "{}\nstep {{\n  choose {{\n    pick\n    reset\n  }}\n}}\n\nspec main {{ fair reset }}\n",
            cell.replace("pub ", "")
        );
        let models: [(&str, Vec<(&str, &str)>, [&str; 2]); 3] = [
            (
                "choose-weak",
                vec![("main.tal", weak.as_str()), ("cell.tal", cell)],
                ["a.pick", "a.reset"],
            ),
            (
                "choose-strong",
                vec![("main.tal", strong.as_str()), ("cell.tal", cell)],
                ["a.pick", "a.reset"],
            ),
            (
                "choose-alone",
                vec![("main.tal", alone.as_str())],
                ["pick", "reset"],
            ),
        ];
        let native: &[&str] = &["--engine", "native", "--workers", "2"];
        let tlc: &[&str] = &[
            "--engine",
            "tlc",
            "--workers",
            "2",
            "--memory-limit",
            "2667",
        ];
        let mut engines = vec![native];
        if !crate::support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            engines.push(tlc);
        }
        for arguments in engines {
            for (name, files, expected) in &models {
                let (text, report) = reports(name, files, arguments);
                assert_eq!(loop_actions(&report), expected, "{name}: {report}");
                assert!(!text.contains("never happens"), "{name}: {text}");
                assert!(!text.contains("would rule this run out"), "{name}: {text}");
                let job = report["jobs"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|job| job["actual"] == "Counterexample")
                    .unwrap();
                assert_eq!(
                    job["diagnosis"]["actions"].as_array().map(Vec::len),
                    Some(0),
                    "{name}: {report}"
                );
            }
        }
    }
}

mod tool_z3 {
    use super::*;

    #[test]
    fn a_fairness_hint_names_an_action_of_an_instance_as_the_trace() {
        let test = "a_fairness_hint_names_an_action_of_an_instance_as_the_trace";
        talia::test_tools::require_tool("Z3", talia::symbolic::solver::discover(), test);
        let arguments = &Z3;
        let clash = clash();
        let models: [(&str, Vec<(&str, &str)>, &str, &str); 4] = [
            (
                "indexed",
                vec![("main.tal", INDEXED), ("cell.tal", CELL)],
                "cs[0].inc",
                "fair cs[i].inc",
            ),
            (
                "clash",
                vec![("main.tal", clash.as_str()), ("cell.tal", CELL)],
                "cs[0].inc",
                "fair cs[n].inc",
            ),
            (
                "nested",
                vec![
                    ("main.tal", NESTED),
                    ("outer.tal", OUTER),
                    ("cell.tal", CELL),
                ],
                "os[0].b.inc",
                "fair os[i].b.inc",
            ),
            (
                "plain",
                vec![("main.tal", PLAIN), ("cell.tal", CELL)],
                "a.add(2)",
                "fair a.add",
            ),
        ];
        for (name, files, call, fair) in &models {
            let (text, report) = reports(name, files, arguments);
            let line = format!(
                "{call} stays enabled from step 0 and never happens; {fair} would rule this run out"
            );
            assert!(text.contains(&line), "{name}: {text}");
            for shown in [&text, &report.to_string()] {
                assert!(!shown.contains("__"), "{name}: {shown}");
                assert!(!shown.contains("$index"), "{name}: {shown}");
            }
        }
    }
}
