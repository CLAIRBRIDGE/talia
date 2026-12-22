use std::{collections::BTreeMap, process::Command};

mod asserts;
mod diagnosis_names;
mod index_names;
mod indexed_reach;
mod mapped_indexed;
mod second_audit;
mod tool_tlc;
mod tool_z3;

const CELL: &str = "param id: Int

param bad: Int

param stuck: Int

pub state n: Int

init { n = 0 }

pub action inc {
  require n < 2 && id != stuck
  next { n' = if id == bad { n + 3 } else { n + 1 } }
}

invariant small { n <= 2 }

invariant grows { n' == n + 1 }

temporal ends { eventually { n >= 1 } }
";

fn indexed(domain: &str, bad: u8, stuck: u8, spec: &str) -> String {
    format!(
        "use cell

param d: Set(Int)

inst cs[i in d] = cell(id = i, bad = {bad}, stuck = {stuck})

step {{
  choose {{
    choose i in d {{ cs[i].inc }}
    next {{}}
  }}
}}

spec main {{
  fair cs[i].inc
{spec}}}

scenario two {{ d = {domain} }}
"
    )
}

fn hand(bad: u8, stuck: u8) -> String {
    format!(
        "use cell

inst c0 = cell(id = 0, bad = {bad}, stuck = {stuck})

inst c1 = cell(id = 1, bad = {bad}, stuck = {stuck})

step {{
  choose {{
    c0.inc
    c1.inc
    next {{}}
  }}
}}

invariant small {{ c0.n <= 2 && c1.n <= 2 }}

invariant grows {{
  (c0.n' == c0.n || c0.n' == c0.n + 1) && (c1.n' == c1.n || c1.n' == c1.n + 1)
}}

temporal ends {{ eventually {{ c0.n >= 1 }} && eventually {{ c1.n >= 1 }} }}

spec main {{
  fair c0.inc
  fair c1.inc
  check small, grows, ends
}}
"
    )
}

#[derive(Debug, Clone, PartialEq)]
struct Result {
    actual: String,
    reason: String,
    calls: Vec<String>,
}

fn run(name: &str, files: &[(&str, &str)], arguments: &[&str]) -> BTreeMap<String, Result> {
    let folder = crate::support::test_folder("instance_jobs").join(name);
    std::fs::create_dir_all(&folder).unwrap();
    for (file, text) in files {
        std::fs::write(folder.join(file), text).unwrap();
    }
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(folder.join("main.tal"))
        .args(arguments)
        .args(["--json", "--timeout", "120"])
        .output()
        .unwrap();
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|e| {
        panic!(
            "{name}: {e}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    let jobs = report["jobs"]
        .as_array()
        .unwrap_or_else(|| panic!("{name}: {report}"));
    jobs.iter()
        .filter(|job| job["property"] != "<structural>")
        .map(|job| {
            let calls = job["trace"]["steps"]
                .as_array()
                .into_iter()
                .flatten()
                .skip(1)
                .map(|step| step["action"]["call"].as_str().unwrap_or("").to_string())
                .collect();
            let key = format!(
                "{}{}",
                job["property"].as_str().unwrap(),
                job["scenario"]
                    .as_str()
                    .filter(|scenario| *scenario != "two" && *scenario != "main")
                    .map(|scenario| format!("@{scenario}"))
                    .unwrap_or_default()
            );
            let result = Result {
                actual: job["actual"].as_str().unwrap().to_string(),
                reason: job["reason"].as_str().unwrap_or("").to_string(),
                calls,
            };
            (key, result)
        })
        .collect()
}

fn verdicts(jobs: &BTreeMap<String, Result>) -> BTreeMap<String, String> {
    jobs.iter()
        .map(|(property, result)| {
            let short = property.rsplit('.').next().unwrap().to_string();
            (short, result.actual.clone())
        })
        .collect()
}

pub(super) fn assert_indexed_equals_hand(arguments: &[&str], holds: &str) {
    let engine = arguments[1];
    let mut wrong = Vec::new();
    for (bad, stuck) in [(9, 9), (1, 9), (9, 1)] {
        let entry = indexed("set.of(0, 1)", bad, stuck, "");
        let name = format!("{engine}-indexed-{bad}-{stuck}");
        let indexed = run(
            &name,
            &[("main.tal", &entry), ("cell.tal", CELL)],
            arguments,
        );
        let entry = hand(bad, stuck);
        let name = format!("{engine}-hand-{bad}-{stuck}");
        let hand = run(
            &name,
            &[("main.tal", &entry), ("cell.tal", CELL)],
            arguments,
        );
        if verdicts(&indexed) != verdicts(&hand) {
            wrong.push(format!("bad={bad} stuck={stuck}: {indexed:?} != {hand:?}"));
        }
        let expected = match (bad, stuck) {
            (9, 9) => [("cs.small", holds), ("cs.grows", holds), ("cs.ends", holds)],
            (1, _) => [
                ("cs[1].small", "Counterexample"),
                ("cs[1].grows", "Counterexample"),
                ("cs.ends", holds),
            ],
            _ => [
                ("cs.small", holds),
                ("cs.grows", holds),
                ("cs[1].ends", "Counterexample"),
            ],
        };
        for (property, actual) in expected {
            match indexed.get(property) {
                Some(result) if result.actual == actual => {
                    let last = result.calls.last().map(String::as_str).unwrap_or("");
                    let step = property.starts_with("cs[1]") && !property.ends_with(".ends");
                    if step && !last.starts_with("cs[1].") {
                        wrong.push(format!("{property}: trace {:?}", result.calls));
                    }
                }
                other => wrong.push(format!("bad={bad} stuck={stuck} {property}: {other:?}")),
            }
        }
    }
    assert!(wrong.is_empty(), "{arguments:?}:\n{}", wrong.join("\n"));
}

#[test]
fn indexed_jobs_equal_hand_models_on_native() {
    assert_indexed_equals_hand(&["--engine", "native", "--workers", "2"], "Holds");
}

pub(super) fn assert_plain_frame(arguments: &[&str]) {
    let engine = arguments[1];
    let cell = format!("{CELL}\ninvariant probe {{ grows && n <= 2 }}\n");
    let mut wrong = Vec::new();
    for bad in [9, 0] {
        let entry = format!(
            "use cell

inst a = cell(id = 0, bad = {bad}, stuck = 9)

inst b = cell(id = 1, bad = 9, stuck = 9)

step {{
  choose {{
    a.inc
    b.inc
    next {{}}
  }}
}}

invariant reads {{ a.grows }}

spec main {{ check a.grows, a.probe, b.grows, reads }}
"
        );
        let name = format!("{engine}-plain-{bad}");
        let jobs = run(
            &name,
            &[("main.tal", &entry), ("cell.tal", &cell)],
            arguments,
        );
        let fails = if bad == 0 { "Counterexample" } else { "Holds" };
        let holds = if engine == "symbolic" {
            "BoundedHolds"
        } else {
            "Holds"
        };
        let fails = if fails == "Holds" { holds } else { fails };
        for (property, actual) in [
            ("a.grows", fails),
            ("a.probe", fails),
            ("reads", fails),
            ("b.grows", holds),
        ] {
            if jobs.get(property).map(|result| result.actual.as_str()) != Some(actual) {
                wrong.push(format!("bad={bad} {property}: {:?}", jobs.get(property)));
            }
        }
    }
    assert!(wrong.is_empty(), "{arguments:?}:\n{}", wrong.join("\n"));
}

#[test]
fn a_plain_step_invariant_has_the_frame() {
    assert_plain_frame(&["--engine", "native", "--workers", "2"]);
}

pub(super) fn assert_forms(arguments: &[&str], holds: &str) {
    let engine = arguments[1];
    let cell = CELL.replace(
        "temporal ends { eventually { n >= 1 } }\n",
        "step {\n  choose {\n    inc\n    next {}\n  }\n}\n",
    );
    let mut wrong = Vec::new();
    for bad in [9, 1] {
        let plain = format!(
            "use cell

inst c0 = cell(id = 0, bad = {bad}, stuck = 9)

inst c1 = cell(id = 1, bad = {bad}, stuck = 9)

step {{
  choose {{
    c0.inc
    c1.inc
    next {{}}
  }}
}}

invariant grows {{ c0.grows && c1.grows }}

spec main {{ check grows }}
"
        );
        let indexed = indexed("set.of(0, 1)", bad, 9, "  check cs.grows\n");
        let mapped = format!(
            "use cell

state xs[0..1]: Int

init {{ xs |-> 0 }}

inst cs[i in 0..1] = cell(id = i, bad = {bad}, stuck = 9) maps {{ n = xs[i] }}

action up(i: Int) {{
  require i in 0..1 && xs[i] < 2
  next {{ xs'[i] = if i == {bad} {{ xs[i] + 2 }} else {{ xs[i] + 1 }} }}
}}

step {{
  choose {{
    choose i in 0..1 {{ up(i) }}
    next {{}}
  }}
}}

spec main {{
  expect Holds for cs.grows
  check cs.grows
}}
"
        );
        let mut seen = Vec::new();
        for (form, entry) in [("plain", plain), ("indexed", indexed), ("mapped", mapped)] {
            let name = format!("{engine}-form-{form}-{bad}");
            let jobs = run(
                &name,
                &[("main.tal", &entry), ("cell.tal", &cell)],
                arguments,
            );
            let actual = jobs
                .values()
                .map(|result| result.actual.clone())
                .collect::<Vec<_>>();
            seen.push((form, actual));
        }
        let expected = if bad == 1 { "Counterexample" } else { holds };
        for (form, actual) in &seen {
            if actual != &vec![expected.to_string()] {
                wrong.push(format!("bad={bad} {form}: {actual:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{arguments:?}:\n{}", wrong.join("\n"));
}

#[test]
fn each_form_of_the_frame_gives_one_verdict() {
    assert_forms(&["--engine", "native", "--workers", "2"], "Holds");
}

#[test]
fn a_guard_of_the_entry_changes_the_jobs() {
    let cell = format!("{CELL}\ninvariant still {{ n == 0 }}\n");
    let entry = indexed("set.of(0, 1)", 9, 9, "  check cs.still, cs.grows\n").replace(
        "choose i in d { cs[i].inc }",
        "choose i in d {\n      require i == 0\n      cs[i].inc\n    }",
    );
    let jobs = run(
        "guard",
        &[("main.tal", &entry), ("cell.tal", &cell)],
        &["--engine", "native", "--workers", "2"],
    );
    assert_eq!(jobs["cs[0].still"].actual, "Counterexample", "{jobs:?}");
    assert_eq!(jobs["cs.grows"].actual, "Holds", "{jobs:?}");
}

#[test]
fn an_empty_index_set_checks_nothing() {
    let entry = indexed("set.of(0, 1)", 1, 9, "").replace(
        "scenario two",
        "scenario none { d = set.empty() }\n\nscenario two",
    );
    let jobs = run(
        "empty",
        &[("main.tal", &entry), ("cell.tal", CELL)],
        &["--engine", "native", "--workers", "2"],
    );
    for property in ["cs.small@none", "cs.grows@none", "cs.ends@none"] {
        let result = &jobs[property];
        assert_eq!(
            (result.actual.as_str(), result.reason.as_str()),
            ("Holds", "tautology"),
            "{property}: {jobs:?}"
        );
    }
    assert_eq!(jobs["cs[1].small"].actual, "Counterexample", "{jobs:?}");
}

#[test]
fn a_check_list_and_expect_name_the_jobs() {
    let spec = "  expect Counterexample for cs.small\n  check cs.small\n";
    let entry = indexed("set.of(0, 1)", 1, 9, spec);
    let folder = crate::support::test_folder("instance_jobs").join("expect");
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join("main.tal"), &entry).unwrap();
    std::fs::write(folder.join("cell.tal"), CELL).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(folder.join("main.tal"))
        .args(["--json", "--workers", "2"])
        .output()
        .unwrap();
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let jobs = report["jobs"].as_array().unwrap();
    let properties = jobs
        .iter()
        .map(|job| job["property"].as_str().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(properties, ["<structural>", "cs[1].small"], "{report}");
    assert_eq!(jobs[1]["matched"], true, "{report}");
    assert!(output.status.success(), "{report}");
}

#[test]
fn an_indexed_job_keeps_the_symmetry() {
    let cell = "pub state n: Int\n\ninit { n = 0 }\n\npub action inc {\n  require n < 2\n  next { n' = n + 1 }\n}\n\ninvariant small { n <= 1 }\n\ninvariant grows { n' == n + 1 }\n";
    let entry = |symmetric: &str| {
        format!(
            "use cell\n\ntype Node {{\n  A\n  B\n}}\n\nparam d: Set(Node)\n\ninst cs[i in d] = cell()\n\nstep {{\n  choose i in d {{ cs[i].inc }}\n}}\n\nspec main {{\n  allow Deadlock\n{symmetric}}}\n\nscenario two {{ d = {{A, B}} }}\n"
        )
    };
    let mut seen = Vec::new();
    for (name, spec) in [("plain", ""), ("symmetric", "  symmetric d\n")] {
        let entry = entry(spec);
        let jobs = run(
            &format!("symmetry-{name}"),
            &[("main.tal", &entry), ("cell.tal", cell)],
            &["--engine", "native", "--workers", "2"],
        );
        assert!(
            jobs.keys().any(|property| property.starts_with("cs[")),
            "{name}: {jobs:?}"
        );
        seen.push(verdicts(&jobs));
    }
    assert_eq!(seen[0], seen[1]);
    assert_eq!(seen[0]["small"], "Counterexample");
    assert_eq!(seen[0]["grows"], "Holds");
}

#[test]
fn an_indexed_temporal_property_reads_a_step() {
    let cell = "pub state n: Int\n\ninit { n = 0 }\n\npub action inc {\n  require n < 2\n  next { n' = n + 1 }\n}\n\npub action reset {\n  require n == 2\n  next { n' = 0 }\n}\n\ntemporal live { always { eventually { n' > n } } }\n";
    for reset in [true, false] {
        let indexed_fair = if reset {
            "  fair cs[i].inc\n  fair cs[i].reset\n"
        } else {
            "  fair cs[i].inc\n"
        };
        let plain_fair = if reset {
            "  fair c0.inc\n  fair c0.reset\n  fair c1.inc\n  fair c1.reset\n"
        } else {
            "  fair c0.inc\n  fair c1.inc\n"
        };
        let indexed = format!(
            "use cell\n\ninst cs[i in 0..1] = cell()\n\nstep {{\n  choose i in 0..1 {{\n    choose {{\n      cs[i].inc\n      cs[i].reset\n    }}\n  }}\n}}\n\nspec main {{\n{indexed_fair}}}\n"
        );
        let plain = format!(
            "use cell\n\ninst c0 = cell()\n\ninst c1 = cell()\n\nstep {{\n  choose {{\n    c0.inc\n    c0.reset\n    c1.inc\n    c1.reset\n  }}\n}}\n\nspec main {{\n{plain_fair}}}\n"
        );
        let arguments = ["--engine", "native", "--workers", "2"];
        let name = format!("live-indexed-{reset}");
        let indexed = run(
            &name,
            &[("main.tal", &indexed), ("cell.tal", cell)],
            &arguments,
        );
        let name = format!("live-plain-{reset}");
        let plain = run(
            &name,
            &[("main.tal", &plain), ("cell.tal", cell)],
            &arguments,
        );
        let expected = if reset { "Holds" } else { "Counterexample" };
        let indexed = indexed
            .iter()
            .map(|(property, result)| (second_audit::any_index(property), result))
            .collect::<BTreeMap<_, _>>();
        let live = if reset { "cs.live" } else { "cs[*].live" };
        assert_eq!(indexed[live].actual, expected, "{indexed:?}");
        assert_eq!(plain["c0.live"].actual, expected, "{plain:?}");
        assert_eq!(plain["c1.live"].actual, expected, "{plain:?}");
    }
}

#[test]
fn a_view_that_hides_the_cell_state_is_not_safe_for_the_jobs() {
    let entry = "use cell\n\nstate t: Int\n\ninit { t = 0 }\n\ninst cs[i in 0..1] = cell(id = i, bad = 9, stuck = 9)\n\naction tick {\n  require t < 1\n  next { t' = t + 1 }\n}\n\nstep {\n  choose {\n    choose i in 0..1 { cs[i].inc }\n    tick\n  }\n}\n\nderived shown = t\n\nspec main {\n  allow Deadlock\n  view shown\n  check cs.small\n}\n";
    let folder = crate::support::test_folder("instance_jobs").join("view");
    std::fs::create_dir_all(&folder).unwrap();
    std::fs::write(folder.join("main.tal"), entry).unwrap();
    std::fs::write(folder.join("cell.tal"), CELL).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(folder.join("main.tal"))
        .args(["--json", "--workers", "2"])
        .output()
        .unwrap();
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let job = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "cs.small")
        .unwrap_or_else(|| panic!("{report}"));
    assert_eq!(job["actual"], "Holds", "{job}");
    assert_eq!(job["view"]["state"], "unknown", "{job}");
    assert_eq!(job["matched"], false, "{job}");
}
