use super::*;
use crate::support;

pub(super) const NATIVE: [&str; 4] = ["--engine", "native", "--workers", "2"];
pub(super) const TLC: [&str; 6] = [
    "--engine",
    "tlc",
    "--workers",
    "2",
    "--memory-limit",
    "3000",
];
pub(super) const Z3: [&str; 4] = ["--engine", "symbolic", "--length", "6"];

pub(super) fn engines(test: &str) -> Vec<&'static [&'static str]> {
    let mut engines: Vec<&'static [&'static str]> = vec![&NATIVE];
    if !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        engines.push(&TLC);
    }
    if !support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        engines.push(&Z3);
    }
    engines
}

pub(super) fn any_index(property: &str) -> String {
    let mut text = String::new();
    let mut inside = false;
    for character in property.chars() {
        match character {
            '[' => {
                inside = true;
                text.push_str("[*");
            }
            ']' => {
                inside = false;
                text.push(']');
            }
            _ if inside => {}
            _ => text.push(character),
        }
    }
    text
}

fn assert_jobs(name: &str, files: &[(&str, &str)], arguments: &[&str], expected: &[(&str, &str)]) {
    let engine = arguments[1];
    let jobs = run(&format!("audit2-{engine}-{name}"), files, arguments);
    let shown = jobs
        .iter()
        .map(|(property, result)| (any_index(property), result))
        .collect::<BTreeMap<_, _>>();
    assert_eq!(
        shown.keys().map(String::as_str).collect::<Vec<_>>(),
        {
            let mut names = expected.iter().map(|(name, _)| *name).collect::<Vec<_>>();
            names.sort_unstable();
            names
        },
        "{name} on {engine}: {jobs:?}"
    );
    for (property, verdict) in expected {
        let result = shown[*property];
        let holds = matches!(
            (engine, result.actual.as_str()),
            ("symbolic", "BoundedHolds") | ("native" | "tlc", "Holds")
        );
        let always = result.reason == "tautology"
            && matches!(result.actual.as_str(), "Holds" | "BoundedHolds");
        let right = match *verdict {
            "Holds" => holds && !always,
            "AlwaysTrue" => always,
            "HoldsOrAlwaysTrue" => holds || always,
            other => result.actual == other,
        };
        assert!(
            right,
            "{name} on {engine}: {property} is not {verdict}: {jobs:?}"
        );
    }
}

pub(super) fn talia(
    name: &str,
    files: &[(&str, &str)],
    arguments: &[&str],
) -> std::process::Output {
    let folder = crate::support::test_folder("instance_jobs").join(format!("audit2-{name}"));
    std::fs::create_dir_all(&folder).unwrap();
    for (file, text) in files {
        std::fs::write(folder.join(file), text).unwrap();
    }
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(folder.join("main.tal"))
        .args(arguments)
        .args(["--timeout", "120"])
        .output()
        .unwrap()
}

pub(super) fn warnings(output: &std::process::Output, kind: &str) -> Vec<String> {
    let report: serde_json::Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", String::from_utf8_lossy(&output.stderr)));
    report["warnings"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|warning| warning["kind"] == kind)
        .map(|warning| warning["message"].as_str().unwrap().to_string())
        .collect()
}

const COUNTER: &str = "pub state n: Int

init { n = 0 }

pub action inc {
  require n < 2
  next { n' = n + 1 }
}
";

const OUTER: &str = "use cell

inst bs[j in 0..1] = cell()

pub state m: Int

init { m = 0 }

pub action go { choose j in 0..1 { bs[j].inc } }

invariant mok { m == 0 }
";

fn nested_cell(twin: bool) -> String {
    let (ok, grows) = if twin {
        ("n <= 2", "n' > n + 1")
    } else {
        ("n <= 1", "n' > n")
    };
    format!(
        "{COUNTER}
pub invariant ok {{ {ok} }}

pub invariant grows {{ {grows} }}

temporal ends {{ eventually {{ n >= 1 }} }}
"
    )
}

#[test]
fn a_nested_indexed_job_names_the_index_of_each_level() {
    let entry = "use outer

inst os[i in 0..1] = outer()

step {
  choose {
    choose i in 0..1 { os[i].go }
    next {}
  }
}

spec main {
  expect Counterexample for os.bs.ok
  check os.bs.ok
}
";
    let jobs = run(
        "audit2-nested-name",
        &[
            ("main.tal", entry),
            ("outer.tal", OUTER),
            ("cell.tal", &nested_cell(false)),
        ],
        &NATIVE,
    );
    assert_eq!(jobs.len(), 1, "{jobs:?}");
    let (property, result) = jobs.iter().next().unwrap();
    assert_eq!(any_index(property), "os[*].bs[*].ok", "{jobs:?}");
    assert_eq!(result.actual, "Counterexample", "{jobs:?}");
    assert_eq!(result.calls.len(), 2, "{jobs:?}");
    let outer = &property[..property.find("].").unwrap() + 1];
    for call in &result.calls {
        assert!(call.starts_with(outer), "{property}: {jobs:?}");
    }
}

const NAMES: [(&str, &str); 2] = [
    (
        "cell.tal",
        "param id: Int

pub state n: Int

init { n = 0 }

pub action inc {
  require n < 2
  next { n' = n + 1 }
}

pub derived d = n * 10 + id

pub invariant grows { n' > n }

invariant dok { d < 20 + id }
",
    ),
    (
        "main.tal",
        "use cell

inst a = cell(id = 7)

inst cs[i in 0..1] = cell(id = i)

step {
  choose {
    a.inc
    choose i in 0..1 { cs[i].inc }
    next {}
  }
}

spec main {}
",
    ),
];

#[test]
fn a_user_names_an_indexed_job_as_the_report_shows_it() {
    for (selected, shown) in [("cs.dok", "cs[*].dok"), ("a.dok", "a.dok")] {
        let jobs = run(
            &format!("audit2-names-{selected}"),
            &NAMES,
            &["--engine", "native", "--property", selected],
        );
        let checked = jobs
            .iter()
            .filter(|(_, result)| result.reason != "not selected")
            .map(|(name, result)| (any_index(name), result.actual.as_str()))
            .collect::<Vec<_>>();
        assert_eq!(checked, [(shown.to_string(), "Counterexample")], "{jobs:?}");
        assert_eq!(jobs.len(), 4, "{jobs:?}");
    }
    for arguments in [
        &["--property", "cs.dok_each_index"][..],
        &["--property", "cs.dok", "--scenario", "none"],
        &["--property", "nope"],
    ] {
        let output = talia("names-unknown", &NAMES, arguments);
        let text = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{arguments:?}: {text}");
        assert!(text.contains("unknown "), "{arguments:?}: {text}");
        let listed = text.split_once(" names: ").unwrap().1;
        for hidden in ["__", "each_index", "talia_"] {
            assert!(!listed.contains(hidden), "{arguments:?}: {text}");
        }
    }
    let output = talia("names-list", &NAMES, &["--property", "nope"]);
    let text = String::from_utf8_lossy(&output.stderr);
    assert!(
        text.contains("Valid property names: <structural>, a.dok, a.grows, cs.dok, cs.grows"),
        "{text}"
    );
}

#[test]
fn a_view_message_names_an_indexed_job_as_the_report_shows_it() {
    for (view, hides) in [("t", true), ("(t, cs[0].n, cs[1].n, a.n)", false)] {
        let entry = format!(
            "use cell

state t: Int

init {{ t = 0 }}

inst a = cell(id = 7)

inst cs[i in 0..1] = cell(id = i)

step {{
  choose {{
    a.inc
    choose i in 0..1 {{ cs[i].inc }}
    next {{}}
  }}
}}

derived shown = {view}

spec main {{
  view shown
  check cs.dok
}}
"
        );
        let output = talia(
            &format!("names-view-{hides}"),
            &[NAMES[0], ("main.tal", &entry)],
            &["--engine", "native", "--json"],
        );
        let messages = warnings(&output, "view_hides_state");
        let of_job = messages
            .iter()
            .filter(|message| message.starts_with("cs.dok reads cs.n, which view shown hides"))
            .count();
        assert_eq!(of_job, usize::from(hides), "{messages:?}");
        for message in &messages {
            assert!(!message.contains("each_index"), "{messages:?}");
            assert!(!message.contains("__"), "{messages:?}");
        }
    }
}

#[test]
fn a_reach_of_an_indexed_instance_is_not_silent() {
    let cell = format!("{COUNTER}\nreach done {{ n == 5 }}\n");
    let entry = |indexed: bool| {
        let (instance, step) = if indexed {
            (
                "\ninst cs[i in 0..1] = cell()\n",
                "\n    choose i in 0..1 { cs[i].inc }",
            )
        } else {
            ("", "")
        };
        format!(
            "use cell

inst a = cell()
{instance}
step {{
  choose {{
    a.inc{step}
    next {{}}
  }}
}}

spec main {{}}
"
        )
    };
    for indexed in [true, false] {
        let main = entry(indexed);
        let files = [("main.tal", main.as_str()), ("cell.tal", cell.as_str())];
        let name = format!("reach-{indexed}");
        let output = talia(&name, &files, &["--engine", "native", "--json"]);
        let messages = warnings(&output, "not_checked_yet");
        assert!(messages.is_empty(), "{messages:?}");
        let human = talia(&name, &files, &["--engine", "native"]);
        let shown = String::from_utf8_lossy(&human.stdout).to_string()
            + &String::from_utf8_lossy(&human.stderr);
        assert!(!shown.contains("not checked yet"), "{shown}");
        assert_eq!(
            shown.contains("cs[0].done: expected Witness, got Unreachable"),
            indexed,
            "{shown}"
        );
        let jobs = run(&format!("audit2-{name}-jobs"), &files, &NATIVE);
        let expected: &[&str] = if indexed {
            &["a.done", "cs[0].done"]
        } else {
            &["a.done"]
        };
        assert_eq!(jobs.keys().collect::<Vec<_>>(), expected, "{jobs:?}");
        for result in jobs.values() {
            assert_eq!(result.actual, "Unreachable", "{jobs:?}");
        }
    }
}

#[test]
fn an_assert_under_maps_is_not_silent() {
    let cell = "pub state n: Int

init { n = 0 }

pub action go(k: Int) {
  require n == 0 && k in 1..2
  assert not_two { k != 2 }
  next { n' = 1 }
}

step {
  choose {
    choose k in 1..2 { go(k) }
    next {}
  }
}
";
    let mapped = "use cell

state x: Int

init { x = 0 }

action up {
  require x == 0
  next { x' = 1 }
}

inst c = cell() maps { n = x }

step {
  choose {
    up
    next {}
  }
}

spec main {}
";
    let plain = "use cell

inst c = cell()

step {
  choose {
    choose k in 1..2 { c.go(k) }
    next {}
  }
}

spec main {}
";
    let files = [("main.tal", mapped), ("cell.tal", cell)];
    let output = talia("assert-maps", &files, &["--engine", "native", "--json"]);
    assert!(warnings(&output, "not_checked_yet").is_empty());
    let jobs = run("audit2-assert-maps-jobs", &files, &NATIVE);
    assert_eq!(jobs["c.not_two"].actual, "Counterexample", "{jobs:?}");
    let files = [("main.tal", plain), ("cell.tal", cell)];
    let output = talia("assert-plain", &files, &["--engine", "native", "--json"]);
    assert!(warnings(&output, "not_checked_yet").is_empty());
    let jobs = run("audit2-assert-plain-jobs", &files, &NATIVE);
    assert_eq!(jobs["c.not_two"].actual, "Counterexample", "{jobs:?}");
}

mod tool_apalache {
    use super::*;

    #[test]
    fn apalache_takes_an_empty_set_of_a_scenario() {
        let test = "apalache_takes_an_empty_set_of_a_scenario";
        if support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test) {
            return;
        }
        let cell = format!(
            "{COUNTER}
invariant small {{ n <= 1 }}

invariant grows {{ n' > n }}
"
        );
        let entry = "use cell

param d: Set(Int)

inst cs[i in d] = cell()

step {
  choose {
    choose i in d { cs[i].inc }
    next {}
  }
}

invariant top { all i in d { cs[i].n <= 2 } }

spec main {}

scenario none { d = {} }

scenario one { d = {1} }
";
        let jobs = run(
            "audit2-apalache-empty",
            &[("main.tal", entry), ("cell.tal", &cell)],
            &["--engine", "apalache", "--length", "3"],
        );
        let verdicts = jobs
            .iter()
            .map(|(property, result)| (property.as_str(), result.actual.as_str()))
            .collect::<Vec<_>>();
        assert_eq!(
            verdicts,
            [
                ("cs.grows@none", "BoundedHolds"),
                ("cs.grows@one", "BoundedHolds"),
                ("cs.small@none", "BoundedHolds"),
                ("cs[1].small@one", "Counterexample"),
                ("top@none", "BoundedHolds"),
                ("top@one", "BoundedHolds"),
            ],
            "{jobs:?}"
        );
        for property in ["cs.grows@none", "cs.small@none"] {
            assert_eq!(jobs[property].reason, "tautology", "{jobs:?}");
        }
    }
}

mod tool_tlc {
    use super::*;

    #[test]
    fn tlc_holds_an_indexed_temporal_job_that_is_always_true() {
        let entry = "use cell

inst a = cell()

inst cs[i in 0..1] = cell()

step {
  choose {
    a.inc
    choose i in 0..1 { cs[i].inc }
    next {}
  }
}

spec main {}
";
        let test = "tlc_holds_an_indexed_temporal_job_that_is_always_true";
        for arguments in engines(test) {
            for (name, ids, vac) in [
                ("vac", "set.empty()", "AlwaysTrue"),
                ("vac-twin", "set.of(7)", "Counterexample"),
            ] {
                let cell = format!(
                    "{COUNTER}
temporal vac {{ all id in {ids} {{ eventually {{ n > 5 }} }} }}

temporal low {{ always {{ n <= 0 }} }}
"
                );
                assert_jobs(
                    name,
                    &[("main.tal", entry), ("cell.tal", &cell)],
                    arguments,
                    &[
                        ("a.vac", vac),
                        ("a.low", "Counterexample"),
                        (if name == "vac" { "cs.vac" } else { "cs[*].vac" }, vac),
                        ("cs[*].low", "Counterexample"),
                    ],
                );
            }
        }
    }

    #[test]
    fn a_const_of_the_module_is_not_the_index_set_of_the_entry() {
        let cell = format!(
            "param id: Int

const d = {{0}}

{COUNTER}
invariant small {{ n <= 1 || id == 0 }}

invariant dd {{ 0 in d && !(1 in d) }}
"
        );
        let entry = "use cell

param d: Set(Int)

inst cs[i in d] = cell(id = i)

step {
  choose {
    choose i in d { cs[i].inc }
    next {}
  }
}

invariant top { all i in d { cs[i].n <= 2 } }

spec main {}

scenario two { d = {0, 1} }

scenario zero { d = {0} }
";
        let test = "a_const_of_the_module_is_not_the_index_set_of_the_entry";
        for arguments in engines(test) {
            assert_jobs(
                "const-domain",
                &[("main.tal", entry), ("cell.tal", &cell)],
                arguments,
                &[
                    ("top", "Holds"),
                    ("cs[*].small", "Counterexample"),
                    ("cs.dd", "Holds"),
                    ("top@zero", "Holds"),
                    ("cs.small@zero", "Holds"),
                    ("cs.dd@zero", "Holds"),
                ],
            );
        }
        let jobs = run(
            "audit2-const-domain-index",
            &[("main.tal", entry), ("cell.tal", &cell)],
            &NATIVE,
        );
        assert!(jobs.contains_key("cs[1].small"), "{jobs:?}");
    }

    #[test]
    fn a_let_of_a_step_invariant_is_inside_the_frame() {
        let entry = "use cell

state x: Int

state y: Int

init {
  x = 0
  y = 0
}

action up {
  require x < 2
  next { x' = x + 1 }
}

action other {
  require y < 1
  next { y' = y + 1 }
}

inst a = cell()

inst b = cell()

inst cs[i in 0..1] = cell()

inst c = cell() maps { n = x }

step {
  choose {
    a.inc
    b.inc
    choose i in 0..1 { cs[i].inc }
    up
    other
  }
}

spec main {
  allow Deadlock
  check a.q, b.q, cs.q, c.q
}
";
        let test = "a_let_of_a_step_invariant_is_inside_the_frame";
        for arguments in engines(test) {
            for (name, bound) in [("let", 0), ("let-twin", 10)] {
                let cell = format!(
                    "{COUNTER}
invariant q {{
  let k = 10 // (n' - n)
  k > {bound}
}}

step {{
  choose {{
    inc
    next {{}}
  }}
}}
"
                );
                let expected = if bound == 0 {
                    [
                        ("a.q", "Holds"),
                        ("b.q", "Holds"),
                        ("cs.q", "Holds"),
                        ("c.q", "Holds"),
                    ]
                } else {
                    [
                        ("a.q", "Counterexample"),
                        ("b.q", "Counterexample"),
                        ("cs[*].q", "Counterexample"),
                        ("c.q", "Counterexample"),
                    ]
                };
                assert_jobs(
                    name,
                    &[("main.tal", entry), ("cell.tal", &cell)],
                    arguments,
                    &expected,
                );
            }
        }
    }

    #[test]
    fn an_indexed_instance_inside_an_indexed_instance_has_its_jobs() {
        let entry = "use outer

inst os[i in 0..1] = outer()

step {
  choose {
    choose i in 0..1 { os[i].go }
    next {}
  }
}

invariant rg { all i in 0..1 { all j in 0..1 { os[i].bs[j].grows } } }

invariant rok { all i in 0..1 { all j in 0..1 { os[i].bs[j].ok } } }

spec main {}
";
        let test = "an_indexed_instance_inside_an_indexed_instance_has_its_jobs";
        for arguments in engines(test) {
            for twin in [false, true] {
                let cell = nested_cell(twin);
                let (fails, holds) = ("Counterexample", "Holds");
                let expected = if twin {
                    [
                        ("rg", fails),
                        ("rok", holds),
                        ("os.mok", holds),
                        ("os.bs.ok", holds),
                        ("os[*].bs[*].grows", fails),
                        ("os[*].bs[*].ends", fails),
                    ]
                } else {
                    [
                        ("rg", holds),
                        ("rok", fails),
                        ("os.mok", holds),
                        ("os[*].bs[*].ok", fails),
                        ("os.bs.grows", holds),
                        ("os[*].bs[*].ends", fails),
                    ]
                };
                assert_jobs(
                    &format!("nested-{twin}"),
                    &[
                        ("main.tal", entry),
                        ("outer.tal", OUTER),
                        ("cell.tal", &cell),
                    ],
                    arguments,
                    &expected,
                );
            }
        }
    }

    #[test]
    fn a_mapped_instance_inside_an_indexed_instance_has_its_jobs() {
        let outer = "use cell

pub state x: Int

init { x = 0 }

pub action up {
  require x < 2
  next { x' = x + 1 }
}

inst c = cell() maps { n = x }
";
        let test = "a_mapped_instance_inside_an_indexed_instance_has_its_jobs";
        for arguments in engines(test) {
            for (twin, spec) in [
                (false, "check os.c.small, os.c.grows"),
                (
                    false,
                    "expect Counterexample for os.c.small\n  expect Holds for os.c.grows",
                ),
                (true, "check os.c.small, os.c.grows"),
            ] {
                let (small, grows) = if twin {
                    ("n <= 2", "n' > n + 1")
                } else {
                    ("n <= 1", "n' > n")
                };
                let cell = format!(
                    "{COUNTER}
invariant small {{ {small} }}

invariant grows {{ {grows} }}

step {{
  choose {{
    inc
    next {{}}
  }}
}}
"
                );
                let entry = format!(
                    "use outer

inst os[i in 0..1] = outer()

step {{
  choose {{
    choose i in 0..1 {{ os[i].up }}
    next {{}}
  }}
}}

spec main {{
  {spec}
}}
"
                );
                let expected = if twin {
                    [("os.c.small", "Holds"), ("os[*].c.grows", "Counterexample")]
                } else {
                    [("os[*].c.small", "Counterexample"), ("os.c.grows", "Holds")]
                };
                assert_jobs(
                    &format!("idxmap-{twin}-{}", spec.len()),
                    &[
                        ("main.tal", &entry),
                        ("outer.tal", outer),
                        ("cell.tal", &cell),
                    ],
                    arguments,
                    &expected,
                );
            }
        }
    }

    #[test]
    fn tlc_holds_a_refinement_fairness_job_that_is_always_true() {
        let cell = format!(
            "{COUNTER}
step {{
  choose {{
    inc
    next {{}}
  }}
}}

spec main {{
  fair inc
}}
"
        );
        let test = "tlc_holds_a_refinement_fairness_job_that_is_always_true";
        for arguments in engines(test) {
            for (name, fair, fairness) in [
                ("reffair", "  fair up\n", "Holds"),
                ("reffair-twin", "", "Counterexample"),
            ] {
                let entry = format!(
                    "use cell

param d: Set(Int)

state xs[d]: Int

init {{ xs |-> 0 }}

action up(i: Int) {{
  require i in d && xs[i] < 2
  next {{ xs'[i] = xs[i] + 1 }}
}}

inst cs[i in d] = cell() maps {{ n = xs[i] }}

step {{
  choose {{
    choose i in d {{ up(i) }}
    next {{}}
  }}
}}

spec main {{
{fair}  refines cs
}}

scenario none {{ d = {{}} }}

scenario two {{ d = {{0, 1}} }}
"
                );
                assert_jobs(
                    name,
                    &[("main.tal", &entry), ("cell.tal", &cell)],
                    arguments,
                    &[
                        ("cs@none", "HoldsOrAlwaysTrue"),
                        ("cs.fairness@none", "HoldsOrAlwaysTrue"),
                        ("cs", "Holds"),
                        ("cs.fairness", fairness),
                    ],
                );
            }
        }
    }

    #[test]
    fn a_check_list_makes_the_job_of_a_mapped_property() {
        let entry = "use cell

state x: Int

init { x = 0 }

action up {
  require x < 5
  next { x' = x + 1 }
}

action leap {
  require x == 1
  next { x' = x + 4 }
}

inst c = cell() maps { n = x // 2 }

step {
  choose {
    up
    leap
    next {}
  }
}

spec main { check c.grows, c.one }
";
        let test = "a_check_list_makes_the_job_of_a_mapped_property";
        for arguments in engines(test) {
            for (name, one, verdict) in [
                ("mapped-check", "n' == n + 1", "Counterexample"),
                ("mapped-check-twin", "n' <= n + 2", "Holds"),
            ] {
                let cell = format!(
                    "{COUNTER}
invariant grows {{ n' > n }}

invariant one {{ {one} }}

step {{
  choose {{
    inc
    next {{}}
  }}
}}
"
                );
                assert_jobs(
                    name,
                    &[("main.tal", entry), ("cell.tal", &cell)],
                    arguments,
                    &[("c.grows", "Holds"), ("c.one", verdict)],
                );
            }
        }
    }

    #[test]
    fn tlc_holds_a_temporal_job_of_an_empty_index_set() {
        let cell = format!(
            "{COUNTER}
invariant small {{ n <= 1 }}

invariant grows {{ n' > n }}

temporal ends {{ eventually {{ n >= 1 }} }}
"
        );
        let entry = "use cell

param d: Set(Int)

state x: Int

init { x = 0 }

inst cs[i in d] = cell()

step {
  choose {
    choose i in d { cs[i].inc }
    next {}
  }
}

temporal low { always { x <= 0 } }

spec main {}

scenario none { d = {} }

scenario one { d = {1} }
";
        let test = "tlc_holds_a_temporal_job_of_an_empty_index_set";
        for arguments in engines(test) {
            assert_jobs(
                "empty",
                &[("main.tal", entry), ("cell.tal", &cell)],
                arguments,
                &[
                    ("low@none", "Holds"),
                    ("cs.small@none", "AlwaysTrue"),
                    ("cs.grows@none", "AlwaysTrue"),
                    ("cs.ends@none", "AlwaysTrue"),
                    ("low@one", "Holds"),
                    ("cs[*].small@one", "Counterexample"),
                    ("cs.grows@one", "Holds"),
                    ("cs[*].ends@one", "Counterexample"),
                ],
            );
        }
    }

    #[test]
    fn an_indexed_job_has_any_depth() {
        let test = "an_indexed_job_has_any_depth";
        for arguments in engines(test) {
            for (form, instance, call, path, label) in [
                (
                    "indexed",
                    "inst os[i in 0..0] = outer()",
                    "choose i in 0..0 { os[i].go }",
                    "top.os.bs",
                    "top[*].os[*].bs[*]",
                ),
                (
                    "plain",
                    "inst o = outer()",
                    "o.go",
                    "top.o.bs",
                    "top[*].o.bs[*]",
                ),
            ] {
                if form == "indexed" && arguments[1] == "symbolic" {
                    continue;
                }
                let mid = format!("use outer\n\n{instance}\n\npub action go {{ {call} }}\n");
                let entry = "use mid

inst top[k in 0..1] = mid()

step {
  choose {
    choose k in 0..1 { top[k].go }
    next {}
  }
}

spec main {}
";
                for twin in [false, true] {
                    let cell = nested_cell(twin);
                    let (fails, holds) = ("Counterexample", "Holds");
                    let instance_path = path.rsplit_once('.').unwrap().0;
                    let expected = if twin {
                        [
                            (format!("{instance_path}.mok"), holds),
                            (format!("{path}.ok"), holds),
                            (format!("{label}.grows"), fails),
                            (format!("{label}.ends"), fails),
                        ]
                    } else {
                        [
                            (format!("{instance_path}.mok"), holds),
                            (format!("{label}.ok"), fails),
                            (format!("{path}.grows"), holds),
                            (format!("{label}.ends"), fails),
                        ]
                    };
                    let expected = expected
                        .iter()
                        .map(|(property, verdict)| (property.as_str(), *verdict))
                        .collect::<Vec<_>>();
                    assert_jobs(
                        &format!("depth-{form}-{twin}"),
                        &[
                            ("main.tal", entry),
                            ("mid.tal", &mid),
                            ("outer.tal", OUTER),
                            ("cell.tal", &cell),
                        ],
                        arguments,
                        &expected,
                    );
                }
            }
        }
    }
}
