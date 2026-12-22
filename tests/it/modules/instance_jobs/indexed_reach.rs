use super::second_audit::{talia, warnings};
use crate::support;
use serde_json::Value;

const NATIVE: [&str; 4] = ["--engine", "native", "--workers", "2"];
const TLC: [&str; 6] = [
    "--engine",
    "tlc",
    "--workers",
    "2",
    "--memory-limit",
    "2667",
];
const Z3: [&str; 4] = ["--engine", "symbolic", "--length", "4"];
const APALACHE: [&str; 6] = [
    "--engine",
    "apalache",
    "--length",
    "2",
    "--memory-limit",
    "2667",
];

fn engines(test: &str) -> Vec<&'static [&'static str]> {
    let mut engines: Vec<&'static [&'static str]> = vec![&NATIVE];
    if !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
        engines.push(&TLC);
    }
    if !support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        engines.push(&Z3);
    }
    let apalache = talia::trace::discover_apalache().is_ok();
    if !support::skip_without("Apalache", apalache, test) {
        engines.push(&APALACHE);
    }
    engines
}

fn cell(top: u8) -> String {
    format!(
        "pub state n: Int

init {{ n = 0 }}

pub action inc {{
  require n < {top}
  next {{ n' = n + 1 }}
}}

reach done {{ n == 1 }}

reach never {{ n == 5 }}
"
    )
}

fn indexed(guard: &str, spec: &str) -> String {
    format!(
        "use cell

param d: Set(Int)

inst cs[i in d] = cell()

step {{
  choose {{
    choose i in d {{
      require {guard}
      cs[i].inc
    }}
    next {{}}
  }}
}}

spec main {{
{spec}}}

scenario three {{ d = set.of(0, 1, 2) }}
"
    )
}

fn hand(count: usize, guard: impl Fn(usize) -> String) -> String {
    let instances = (0..count)
        .map(|k| format!("inst a{k} = cell()\n\n"))
        .collect::<String>();
    let steps = (0..count)
        .map(|k| {
            format!(
                "    choose i in {k}..{k} {{\n      require i == {k} && {}\n      a{k}.inc\n    }}\n",
                guard(k)
            )
        })
        .collect::<String>();
    format!(
        "use cell\n\n{instances}step {{\n  choose {{\n{steps}    next {{}}\n  }}\n}}\n\nspec main {{}}\n"
    )
}

fn check_json(name: &str, files: &[(&str, &str)], arguments: &[&str]) -> Value {
    let mut arguments = arguments.to_vec();
    arguments.push("--json");
    let output = talia(&format!("idxreach-{name}"), files, &arguments);
    serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{name}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn job<'a>(report: &'a Value, property: &str, scenario: &str) -> &'a Value {
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| {
            let name = super::second_audit::any_index(job["property"].as_str().unwrap());
            name.replace("[*]", "") == property && job["scenario"] == scenario
        })
        .unwrap_or_else(|| panic!("no job {property} in {scenario}: {report}"))
}

fn parts(job: &Value) -> Vec<(String, String)> {
    job["index_results"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|part| {
            (
                part["property"].as_str().unwrap().to_string(),
                part["actual"].as_str().unwrap().to_string(),
            )
        })
        .collect()
}

fn calls(trace: &Value) -> Vec<String> {
    trace["steps"]
        .as_array()
        .into_iter()
        .flatten()
        .skip(1)
        .map(|step| step["action"]["call"].as_str().unwrap_or("").to_string())
        .collect()
}

fn assert_witness_trace(
    part: &Value,
    index: usize,
    top: i64,
    allowed: impl Fn(usize, &[i64]) -> bool,
) {
    let mut n = vec![0_i64; 3];
    let calls = calls(&part["trace"]);
    assert!(part["trace"]["steps"][0]["initial"] == true, "{part}");
    for call in &calls {
        let k = call
            .strip_prefix("cs[")
            .and_then(|rest| rest.strip_suffix("].inc"))
            .and_then(|k| k.parse::<usize>().ok())
            .unwrap_or_else(|| panic!("a step that is not cs[k].inc: {call}"));
        assert!(
            n[k] < top && allowed(k, &n),
            "{call} is not enabled at {n:?}"
        );
        n[k] += 1;
    }
    assert_eq!(n[index], 1, "the trace {calls:?} ends at {n:?}");
}

fn joined(hand: &[String]) -> (String, Option<usize>) {
    let decider = hand
        .iter()
        .position(|actual| actual == "Unreachable")
        .or_else(|| hand.iter().position(|actual| actual != "Witness"));
    (
        decider.map_or("Witness".to_string(), |index| hand[index].clone()),
        decider,
    )
}

fn assert_equals_hand(
    name: &str,
    arguments: &[&str],
    cell: &str,
    entry: &str,
    by_hand: &str,
    count: usize,
) -> Value {
    let engine = arguments[1];
    let name = format!("{name}-{engine}");
    let files = [("main.tal", entry), ("cell.tal", cell)];
    let indexed = check_json(&name, &files, arguments);
    let files = [("main.tal", by_hand), ("cell.tal", cell)];
    let plain = check_json(&format!("{name}-hand"), &files, arguments);
    let scenario = indexed["jobs"][0]["scenario"].as_str().unwrap().to_string();
    for property in ["done", "never"] {
        let hand = (0..count)
            .map(|k| {
                let job = job(&plain, &format!("a{k}.{property}"), "main");
                job["actual"].as_str().unwrap().to_string()
            })
            .collect::<Vec<_>>();
        let (actual, decider) = joined(&hand);
        let job = job(&indexed, &format!("cs.{property}"), &scenario);
        assert_eq!(job["actual"], actual.as_str(), "{name} {property}: {job}");
        let results = parts(job);
        let uniform = hand.iter().all(|actual| actual == &hand[0]) && actual != "Witness";
        if uniform && !matches!(actual.as_str(), "Unreachable" | "BoundedUnreachable") {
            assert!(results.is_empty(), "{name} {property}: {job}");
            assert_eq!(job["property"], format!("cs.{property}"), "{job}");
            continue;
        }
        let expected = (0..count)
            .map(|k| (format!("cs[{k}].{property}"), hand[k].clone()))
            .collect::<Vec<_>>();
        assert_eq!(results, expected, "{name} {property}: {job}");
        let shown = decider.map_or(format!("cs.{property}"), |k| format!("cs[{k}].{property}"));
        assert_eq!(job["property"], shown.as_str(), "{name}: {job}");
        if actual == "Witness" {
            assert_eq!(
                job["trace"], job["index_results"][0]["trace"],
                "{name}: {job}"
            );
            assert!(job["trace"]["steps"].is_array(), "{name}: {job}");
        }
    }
    assert!(
        warnings_of(&indexed, "not_checked_yet").is_empty(),
        "{indexed}"
    );
    indexed
}

fn warnings_of(report: &Value, kind: &str) -> Vec<String> {
    report["warnings"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|warning| warning["kind"] == kind)
        .map(|warning| warning["message"].as_str().unwrap().to_string())
        .collect()
}

#[test]
fn a_reach_over_index_values_that_are_not_scalars_is_an_error_at_the_inst_line() {
    let cell = cell(2);
    let main = "use cell\n\nparam d: Set((Int, Int))\n\ninst cs[i in d] = cell()\n\nstep {\n  choose i in d { cs[i].inc }\n}\n\nspec main {\n  allow Deadlock\n}\n\nscenario two { d = {(0, 0), (0, 1)} }\n";
    let files = [("main.tal", main), ("cell.tal", cell.as_str())];
    let output = talia("idxreach-tuple", &files, &["--engine", "native"]);
    let shown = String::from_utf8_lossy(&output.stderr).to_string();
    assert_eq!(output.status.code(), Some(2), "{shown}");
    assert!(
        shown.contains(
            "main.tal:5:1: cs.done is a reach of an indexed instance, and Talia cannot check it: \
             an index value is not an integer, a Boolean, a string or an enum value; list the \
             other properties in a check line of the spec, or remove the reach"
        ),
        "{shown}"
    );
}

#[test]
fn a_witness_of_an_index_is_its_own_checked_trace() {
    use talia::{backend, check, explore, modules, trace::Actual};
    let sources = [
        ("main.tal".to_string(), indexed("i in d", "")),
        ("cell.tal".to_string(), cell(2)),
    ]
    .into_iter()
    .collect::<std::collections::BTreeMap<_, _>>();
    let provider = modules::FileMapProvider::new(sources).unwrap();
    let loaded = modules::load(&provider, "main.tal").unwrap();
    let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
    let compilation = backend::compile(&checked, "Model").unwrap();
    let model = &compilation.source;
    let report = explore::check(model, &checked, &compilation.artifacts.jobs);
    let done = report
        .jobs
        .iter()
        .find(|job| checked.names.display(&job.property) == "cs.done")
        .unwrap();
    assert_eq!(done.actual, Actual::Witness, "{done:?}");
    assert!(
        done.trace.is_some() && done.index_name.is_none(),
        "{done:?}"
    );
    assert_eq!(done.index_results.len(), 3, "{done:?}");
    for cut in [false, true] {
        let mut again = report.clone();
        again.jobs = done.index_results.clone();
        if cut {
            again.jobs[1].trace.as_mut().unwrap().steps.pop();
        } else {
            again.jobs[1].trace = None;
        }
        explore::name_indexed_jobs(model, &checked, &mut again);
        assert_eq!(again.jobs.len(), 1, "{:?}", again.jobs);
        let job = &again.jobs[0];
        assert_eq!(job.actual, Actual::NotChecked, "{job:?}");
        assert!(!job.matched, "{job:?}");
        assert_eq!(job.index_name.as_deref(), Some("cs[1].done"), "{job:?}");
        let fault = if cut {
            "has a trace that does not end in a state where it holds"
        } else {
            "has no trace on this engine"
        };
        let expected = format!("not decided: the witness of cs[1].done {fault}");
        assert_eq!(job.error.as_deref(), Some(expected.as_str()), "{job:?}");
        assert_eq!(job.index_results[0].actual, Actual::Witness, "{job:?}");
    }
    let mut again = report.clone();
    again.jobs = done.index_results.clone();
    explore::name_indexed_jobs(model, &checked, &mut again);
    assert_eq!(again.jobs[0].actual, Actual::Witness, "{:?}", again.jobs);
    assert_eq!(again.jobs[0].index_results.len(), 3, "{:?}", again.jobs);
}

mod tool_apalache {
    use super::*;

    #[test]
    fn a_reach_of_an_empty_index_set_checks_nothing() {
        let test = "a_reach_of_an_empty_index_set_checks_nothing";
        let cell = cell(2);
        let entry = indexed("i in d", "").replace(
            "scenario three",
            "scenario none { d = set.empty() }\n\nscenario three",
        );
        let files = [("main.tal", entry.as_str()), ("cell.tal", cell.as_str())];
        for arguments in engines(test) {
            let engine = arguments[1];
            let report = check_json(&format!("empty-{engine}"), &files, arguments);
            for property in ["cs.done", "cs.never"] {
                let job = job(&report, property, "none");
                assert_eq!(job["actual"], "Witness", "{engine}: {job}");
                assert_eq!(job["reason"], "tautology", "{engine}: {job}");
                assert_eq!(job["matched"], true, "{engine}: {job}");
                assert!(job["trace"].is_null() && parts(job).is_empty(), "{job}");
            }
            let done = job(&report, "cs.done", "three");
            assert_eq!(done["actual"], "Witness", "{engine}: {done}");
            assert_eq!(parts(done).len(), 3, "{engine}: {done}");
            assert!(done["reason"].is_null(), "{engine}: {done}");
        }
        let shown = talia("idxreach-empty-text", &files, &["--engine", "native"]);
        let shown = String::from_utf8_lossy(&shown.stdout).to_string();
        assert!(
            shown.contains("always true: holds whatever the model does"),
            "{shown}"
        );
    }

    #[test]
    fn expect_check_and_property_name_the_reach_job() {
        let test = "expect_check_and_property_name_the_reach_job";
        let cell = cell(2);
        let entry = indexed(
            "i in d",
            "  expect Unreachable for cs.never\n  check cs.never\n",
        );
        let files = [("main.tal", entry.as_str()), ("cell.tal", cell.as_str())];
        for arguments in engines(test) {
            let engine = arguments[1];
            let mut arguments = arguments.to_vec();
            arguments.push("--json");
            let output = talia(&format!("idxreach-expect-{engine}"), &files, &arguments);
            let report: Value = serde_json::from_slice(&output.stdout).unwrap();
            let names = report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .map(|job| job["property"].as_str().unwrap())
                .collect::<Vec<_>>();
            let never = job(&report, "cs.never", "three");
            if matches!(engine, "native" | "tlc") {
                assert_eq!(names, ["<structural>", "cs[0].never"], "{report}");
                assert_eq!(never["actual"], "Unreachable", "{never}");
                assert_eq!(never["matched"], true, "{never}");
            } else {
                assert_eq!(names, ["<structural>", "cs[0].never"], "{report}");
                assert_eq!(never["actual"], "BoundedUnreachable", "{never}");
                assert!(never["matched"].is_null(), "{never}");
            }
            assert!(output.status.success(), "{engine}: {report}");
            assert!(warnings(&output, "not_checked_yet").is_empty());
        }
        let entry = indexed("i in d", "  expect Unreachable for cs.never\n");
        let files = [("main.tal", entry.as_str()), ("cell.tal", cell.as_str())];
        let arguments = ["--engine", "native", "--property", "cs.done"];
        let selected = check_json("property", &files, &arguments);
        let done = job(&selected, "cs.done", "three");
        assert_eq!(done["actual"], "Witness", "{done}");
        assert_eq!(parts(done).len(), 3, "{done}");
        let never = job(&selected, "cs.never", "three");
        assert_eq!(never["reason"], "not selected", "{never}");
        assert!(parts(never).is_empty(), "{never}");
        assert_eq!(selected["jobs"].as_array().unwrap().len(), 3, "{selected}");
        let arguments = ["--engine", "native", "--property", "cs[1].done"];
        let indexed = check_json("property-index", &files, &arguments);
        let run = indexed["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|job| job["reason"] != "not selected")
            .collect::<Vec<_>>();
        assert_eq!(run.len(), 1, "{indexed}");
        assert_eq!(run[0]["property"], "cs[1].done", "{indexed}");
        assert_eq!(run[0]["actual"], "Witness", "{indexed}");
        assert_witness_trace(run[0], 1, 2, |_, _| true);
        let arguments = ["--engine", "native", "--property", "cs[7].done"];
        let output = talia("idxreach-property-outside", &files, &arguments);
        let shown = String::from_utf8_lossy(&output.stderr).to_string();
        assert_eq!(output.status.code(), Some(2), "{shown}");
        assert!(
            shown.contains(
                "property \"cs[7].done\" names no index of cs.done; its indexes: cs[0].done, \
             cs[1].done, cs[2].done"
            ),
            "{shown}"
        );
    }

    #[test]
    fn a_reach_over_a_symmetric_index_set_runs_with_no_symmetry_reduction() {
        let cell = cell(2);
        let entry = |spec: &str| {
            format!(
                "use cell\n\ntype Node {{\n  A\n  B\n}}\n\nparam d: Set(Node)\n\ninst cs[i in d] = cell()\n\nstep {{\n  choose i in d {{ cs[i].inc }}\n}}\n\nspec main {{\n  allow Deadlock\n{spec}}}\n\nscenario two {{ d = {{A, B}} }}\n"
            )
        };
        let plain = entry("  expect Unreachable for cs.never\n");
        let symmetric = entry("  symmetric d\n  expect Unreachable for cs.never\n");
        for engine in engines("a_reach_over_a_symmetric_index_set_runs_with_no_symmetry_reduction")
        {
            let files = [("main.tal", plain.as_str()), ("cell.tal", cell.as_str())];
            let plain = check_json("enum", &files, engine);
            let files = [
                ("main.tal", symmetric.as_str()),
                ("cell.tal", cell.as_str()),
            ];
            let reduced = check_json("enum-symmetric", &files, engine);
            for name in ["cs.done", "cs.never"] {
                let (before, after) = (job(&plain, name, "two"), job(&reduced, name, "two"));
                assert_eq!(parts(after), parts(before), "{engine:?} {name}: {reduced}");
                assert_eq!(after["actual"], before["actual"], "{engine:?} {name}");
                assert_eq!(after["matched"], before["matched"], "{engine:?} {name}");
                if engine[1] == "native" {
                    assert_eq!(after["matched"], true, "{name}: {reduced}");
                }
            }
            assert!(
                warnings_of(&reduced, "not_checked_yet").is_empty(),
                "{reduced}"
            );
        }
        let files = [("main.tal", plain.as_str()), ("cell.tal", cell.as_str())];
        let plain = check_json("enum", &files, &NATIVE);
        let expected = [
            ("cs[A].done".to_string(), "Witness".to_string()),
            ("cs[B].done".to_string(), "Witness".to_string()),
        ];
        assert_eq!(parts(job(&plain, "cs.done", "two")), expected, "{plain}");

        let never = entry("  symmetric d\n");
        let files = [("main.tal", never.as_str()), ("cell.tal", cell.as_str())];
        let output = talia("idxreach-symmetric-never", &files, &["--engine", "native"]);
        let shown = String::from_utf8_lossy(&output.stdout).to_string();
        assert_eq!(output.status.code(), Some(1), "{shown}");
        assert!(
            shown.contains("cs[A].never: expected Witness, got Unreachable"),
            "{shown}"
        );
        assert!(
            shown.contains(
                "symmetry not applied: d is named in symmetric, and the reach at one index names A"
            ),
            "{shown}"
        );
    }

    #[test]
    fn a_reach_inside_an_indexed_instance_has_one_witness_for_each_path() {
        let test = "a_reach_inside_an_indexed_instance_has_one_witness_for_each_path";
        let cell = |stuck: u8| {
            format!(
                "param id: Int\n\npub state n: Int\n\ninit {{ n = 0 }}\n\npub action inc {{\n  require n < 2 && id != {stuck}\n  next {{ n' = n + 1 }}\n}}\n\nreach done {{ n == 1 }}\n"
            )
        };
        let outer = "use cell\n\nparam oid: Int\n\ninst bs[j in 0..1] = cell(id = oid * 10 + j)\n\npub action go { choose j in 0..1 { bs[j].inc } }\n";
        let nested = "use outer\n\ninst os[i in 0..1] = outer(oid = i)\n\nstep {\n  choose {\n    choose i in 0..1 { os[i].go }\n    next {}\n  }\n}\n\nspec main {}\n";
        let around = "use outer\n\ninst a = outer(oid = 1)\n\nstep {\n  choose {\n    a.go\n    next {}\n  }\n}\n\nspec main {}\n";
        let pairs = ["os[0].bs[0]", "os[0].bs[1]", "os[1].bs[0]", "os[1].bs[1]"];
        for arguments in engines(test) {
            let engine = arguments[1];
            if engine == "apalache" {
                continue;
            }
            let exact = matches!(engine, "native" | "tlc");
            let missing = if exact {
                "Unreachable"
            } else {
                "BoundedUnreachable"
            };
            for stuck in [10, 99] {
                let cell = cell(stuck);
                let files = [
                    ("main.tal", nested),
                    ("outer.tal", outer),
                    ("cell.tal", cell.as_str()),
                ];
                let report = check_json(&format!("nested-{stuck}-{engine}"), &files, arguments);
                let done = job(&report, "os.bs.done", "main");
                let expected = pairs
                    .iter()
                    .map(|pair| {
                        let actual = if *pair == "os[1].bs[0]" && stuck == 10 {
                            missing
                        } else {
                            "Witness"
                        };
                        (format!("{pair}.done"), actual.to_string())
                    })
                    .collect::<Vec<_>>();
                assert_eq!(parts(done), expected, "{engine}: {done}");
                if stuck == 10 {
                    assert_eq!(done["actual"], missing, "{engine}: {done}");
                    assert_eq!(done["property"], "os[1].bs[0].done", "{engine}: {done}");
                } else {
                    assert_eq!(done["actual"], "Witness", "{engine}: {done}");
                    assert_eq!(done["property"], "os.bs.done", "{engine}: {done}");
                }
                for part in done["index_results"].as_array().unwrap() {
                    if part["actual"] == "Witness" {
                        let pair = part["property"].as_str().unwrap().trim_end_matches(".done");
                        let last = calls(&part["trace"]).pop().unwrap();
                        assert!(last.starts_with(&pair[..5]), "{pair}: {last}");
                    }
                }
                assert!(
                    warnings_of(&report, "not_checked_yet").is_empty(),
                    "{report}"
                );

                let files = [
                    ("main.tal", around),
                    ("outer.tal", outer),
                    ("cell.tal", cell.as_str()),
                ];
                let report = check_json(&format!("around-{stuck}-{engine}"), &files, arguments);
                let done = job(&report, "a.bs.done", "main");
                let first = if stuck == 10 { missing } else { "Witness" };
                let expected = [
                    ("a.bs[0].done".to_string(), first.to_string()),
                    ("a.bs[1].done".to_string(), "Witness".to_string()),
                ];
                assert_eq!(parts(done), expected, "{engine}: {done}");
                assert_eq!(done["actual"], first, "{engine}: {done}");
            }
        }
    }

    #[test]
    fn a_reach_of_an_indexed_mapped_instance_has_one_witness_for_each_index() {
        let test = "a_reach_of_an_indexed_mapped_instance_has_one_witness_for_each_index";
        let cell = "pub state n: Int\n\ninit { n = 0 }\n\npub action inc {\n  require n < 2\n  next { n' = n + 1 }\n}\n\nreach done { n == 2 }\n\nstep {\n  choose {\n    inc\n    next {}\n  }\n}\n";
        let entry = |instances: &str, spec: &str| {
            format!(
                "use cell\n\nstate xs[0..1]: Int\n\ninit {{ xs |-> 0 }}\n\naction up(i: Int) {{\n  require i in 0..1 && xs[i] < 2 && i != 1\n  next {{ xs'[i] = xs[i] + 1 }}\n}}\n\n{instances}\n\nstep {{\n  choose {{\n    choose i in 0..1 {{ up(i) }}\n    next {{}}\n  }}\n}}\n\nspec main {{\n{spec}}}\n"
            )
        };
        let indexed = entry(
            "inst cs[i in 0..1] = cell() maps { n = xs[i] }",
            "  check cs.done\n",
        );
        let by_hand = entry(
            "inst a0 = cell() maps { n = xs[0] }\n\ninst a1 = cell() maps { n = xs[1] }",
            "  check a0.done, a1.done\n",
        );
        for arguments in engines(test) {
            let engine = arguments[1];
            let files = [("main.tal", indexed.as_str()), ("cell.tal", cell)];
            let indexed = check_json(&format!("mapped-{engine}"), &files, arguments);
            let files = [("main.tal", by_hand.as_str()), ("cell.tal", cell)];
            let plain = check_json(&format!("mapped-hand-{engine}"), &files, arguments);
            let hand = ["a0.done", "a1.done"].map(|name| {
                let actual = &job(&plain, name, "main")["actual"];
                actual.as_str().unwrap().to_string()
            });
            let done = job(&indexed, "cs.done", "main");
            let expected = [
                ("cs[0].done".to_string(), hand[0].clone()),
                ("cs[1].done".to_string(), hand[1].clone()),
            ];
            assert_eq!(parts(done), expected, "{engine}: {done}");
            assert_eq!(hand[0], "Witness", "{engine}: {plain}");
            assert_eq!(done["actual"], hand[1].as_str(), "{engine}: {done}");
            assert_eq!(done["property"], "cs[1].done", "{engine}: {done}");
            let witness = &done["index_results"][0]["trace"];
            assert_eq!(calls(witness).len(), 2, "{engine}: {done}");
            assert!(
                warnings_of(&indexed, "not_checked_yet").is_empty(),
                "{indexed}"
            );
        }
    }

    #[test]
    fn a_reach_of_an_indexed_instance_has_one_witness_for_each_index() {
        let test = "a_reach_of_an_indexed_instance_has_one_witness_for_each_index";
        let cell = cell(2);
        for arguments in engines(test) {
            let entry = indexed("i in d", "");
            let by_hand = hand(3, |_| "True".into());
            let report = assert_equals_hand("free", arguments, &cell, &entry, &by_hand, 3);
            let done = job(&report, "cs.done", "three");
            assert_eq!(done["actual"], "Witness", "{done}");
            assert_eq!(done["matched"], true, "{done}");
            let results = done["index_results"].as_array().unwrap();
            assert_eq!(results.len(), 3, "{done}");
            for (index, part) in results.iter().enumerate() {
                assert_witness_trace(part, index, 2, |_, _| true);
            }

            let entry = indexed("i != 1", "");
            let by_hand = hand(3, |k| if k == 1 { "False" } else { "True" }.into());
            let report = assert_equals_hand("blocked", arguments, &cell, &entry, &by_hand, 3);
            let done = job(&report, "cs.done", "three");
            assert_eq!(done["matched"], false, "{done}");
            if matches!(arguments[1], "native" | "tlc") {
                assert_eq!(done["actual"], "Unreachable", "{done}");
                assert_eq!(done["property"], "cs[1].done", "{done}");
            }
            let results = done["index_results"].as_array().unwrap();
            for index in [0, 2] {
                assert_witness_trace(&results[index], index, 2, |k, _| k != 1);
            }
            assert!(results[1]["trace"].is_null(), "{done}");
        }
    }

    #[test]
    fn a_witness_for_each_index_needs_no_state_for_all_indexes() {
        let test = "a_witness_for_each_index_needs_no_state_for_all_indexes";
        let cell = cell(1);
        let spec = "  expect Witness for cs.done\n  expect Unreachable for both\n";
        let entry = indexed("all j in d { j == i || cs[j].n == 0 }", spec)
            .replace(
                "spec main",
                "reach both { cs[0].n == 1 && cs[1].n == 1 }\n\nspec main",
            )
            .replace("set.of(0, 1, 2)", "set.of(0, 1)");
        let by_hand = hand(2, |k| format!("a{}.n == 0", 1 - k));
        for arguments in engines(test) {
            let report = assert_equals_hand("linked", arguments, &cell, &entry, &by_hand, 2);
            let done = job(&report, "cs.done", "three");
            assert_eq!(done["actual"], "Witness", "{done}");
            let results = done["index_results"].as_array().unwrap();
            assert_eq!(results.len(), 2, "{done}");
            for (index, part) in results.iter().enumerate() {
                assert_witness_trace(part, index, 1, |k, n| n[1 - k] == 0);
                assert_eq!(calls(&part["trace"]), [format!("cs[{index}].inc")]);
            }
            let both = job(&report, "both", "three");
            let unreachable = if matches!(arguments[1], "native" | "tlc") {
                "Unreachable"
            } else {
                "BoundedUnreachable"
            };
            assert_eq!(both["actual"], unreachable, "{both}");
        }
    }
}
