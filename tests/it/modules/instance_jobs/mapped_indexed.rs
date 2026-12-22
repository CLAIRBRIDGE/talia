use super::second_audit::{any_index, engines, talia, warnings};
use super::*;

fn cell() -> String {
    format!("{CELL}\nstep {{\n  choose {{\n    inc\n    next {{}}\n  }}\n}}\n")
}

fn flat(bad: u8, stuck: u8, hand: bool, spec: &str) -> String {
    let instances = if hand {
        format!(
            "inst c0 = cell(id = 0, bad = {bad}, stuck = {stuck}) maps {{ n = xs[0] }}

inst c1 = cell(id = 1, bad = {bad}, stuck = {stuck}) maps {{ n = xs[1] }}"
        )
    } else {
        format!(
            "inst cs[i in 0..1] = cell(id = i, bad = {bad}, stuck = {stuck}) maps {{ n = xs[i] }}"
        )
    };
    format!(
        "use cell

state xs[0..1]: Int

init {{ xs |-> 0 }}

action up(i: Int) {{
  require i in 0..1 && xs[i] < 2 && i != {stuck}
  next {{ xs'[i] = if i == {bad} {{ xs[i] + 3 }} else {{ xs[i] + 1 }} }}
}}

{instances}

step {{
  choose {{
    choose i in 0..1 {{ up(i) }}
    next {{}}
  }}
}}

spec main {{
  fair up
{spec}}}
"
    )
}

fn outer(bad: u8, stuck: u8, hand: bool) -> String {
    let instances = if hand {
        format!(
            "inst c0 = cell(id = base, bad = {bad}, stuck = {stuck}) maps {{ n = xs[0] }}

inst c1 = cell(id = base + 1, bad = {bad}, stuck = {stuck}) maps {{ n = xs[1] }}"
        )
    } else {
        format!(
            "inst cs[j in 0..1] = cell(id = base + j, bad = {bad}, stuck = {stuck}) maps {{ n = xs[j] }}"
        )
    };
    format!(
        "use cell

param base: Int

pub state xs[0..1]: Int

init {{ xs |-> 0 }}

pub action up(j: Int) {{
  require j in 0..1 && xs[j] < 2 && base + j != {stuck}
  next {{ xs'[j] = if base + j == {bad} {{ xs[j] + 3 }} else {{ xs[j] + 1 }} }}
}}

{instances}
"
    )
}

const NESTED: &str = "use outer

inst os[i in 0..1] = outer(base = 2 * i)

step {
  choose {
    choose i in 0..1 { choose j in 0..1 { os[i].up(j) } }
    next {}
  }
}

spec main {
  fair os[i].up
  check os.cs.small, os.cs.grows, os.cs.ends
}
";

fn nested_hand() -> String {
    let mut names = Vec::new();
    for property in ["small", "grows", "ends"] {
        for instance in ["o0.c0", "o0.c1", "o1.c0", "o1.c1"] {
            names.push(format!("{instance}.{property}"));
        }
    }
    format!(
        "use outer

inst o0 = outer(base = 0)

inst o1 = outer(base = 2)

step {{
  choose {{
    choose j in 0..1 {{ o0.up(j) }}
    choose j in 0..1 {{ o1.up(j) }}
    next {{}}
  }}
}}

spec main {{
  fair o0.up
  fair o1.up
  check {}
}}
",
        names.join(", ")
    )
}

#[allow(clippy::too_many_arguments)]
fn assert_twin(
    wrong: &mut Vec<String>,
    label: &str,
    indexed: &BTreeMap<String, Result>,
    hand: &BTreeMap<String, Result>,
    instance: &str,
    failing: &str,
    named: &str,
    (bad, stuck): (bool, bool),
) {
    let last = named.rsplit('.').next().unwrap().replace("cs", "");
    if indexed.len() != 3 {
        wrong.push(format!("{label}: the indexed jobs are {indexed:?}"));
    }
    for (property, fails) in [("small", bad), ("grows", bad), ("ends", stuck)] {
        for (name, result) in hand {
            if !name.ends_with(&format!(".{property}")) {
                continue;
            }
            let expected = fails && name.starts_with(&format!("{failing}."));
            if (result.actual == "Counterexample") != expected
                || !matches!(
                    result.actual.as_str(),
                    "Counterexample" | "Holds" | "BoundedHolds"
                )
            {
                wrong.push(format!("{label} hand {name}: {result:?}"));
            }
        }
        let line = if fails {
            format!("{named}.{property}")
        } else {
            format!("{instance}.{property}")
        };
        let Some(result) = indexed.get(&line) else {
            wrong.push(format!("{label}: no job {line}: {indexed:?}"));
            continue;
        };
        if (result.actual == "Counterexample") != fails
            || !matches!(
                result.actual.as_str(),
                "Counterexample" | "Holds" | "BoundedHolds"
            )
        {
            wrong.push(format!("{label} {line}: {result:?}"));
        }
        let call = result.calls.last().map(String::as_str).unwrap_or("");
        if fails && property != "ends" && !call.ends_with(&format!("up({})", &last[1..2])) {
            wrong.push(format!("{label} {line}: trace {:?}", result.calls));
        }
    }
}

#[test]
fn expect_names_a_job_of_an_indexed_mapped_instance() {
    let cell = format!("{}\nreach done {{ n == 2 }}\n", cell());
    let spec = "  expect Counterexample for cs.small\n  expect Holds for cs.ends\n";
    let entry = flat(1, 9, false, spec);
    let files = [("main.tal", entry.as_str()), ("cell.tal", cell.as_str())];
    let arguments = ["--engine", "native", "--json"];
    let output = talia("mapidx-expect", &files, &arguments);
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let matched = |property: &str| {
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == property)
            .map(|job| (job["actual"].as_str().unwrap(), job["matched"] == true))
    };
    assert_eq!(
        matched("cs[1].small"),
        Some(("Counterexample", true)),
        "{report}"
    );
    assert_eq!(matched("cs.ends"), Some(("Holds", true)), "{report}");
    assert!(output.status.success(), "{report}");
    assert!(warnings(&output, "not_checked_yet").is_empty());
    let entry = flat(1, 9, false, "");
    let files = [("main.tal", entry.as_str()), ("cell.tal", cell.as_str())];
    let jobs = run("mapidx-expect-none", &files, &["--engine", "native"]);
    let of_cell = jobs
        .keys()
        .map(|name| any_index(name))
        .filter(|name| {
            ["small", "grows", "ends", "done"]
                .iter()
                .any(|p| name.ends_with(p))
        })
        .collect::<Vec<_>>();
    assert!(of_cell.is_empty(), "{jobs:?}");
}

#[test]
fn the_place_of_an_instance_job_is_the_label_of_an_error_text() {
    let cell = cell();
    let module = outer(3, 9, false);
    let files = [
        ("main.tal", NESTED),
        ("outer.tal", module.as_str()),
        ("cell.tal", cell.as_str()),
    ];
    let output = talia("mapidx-place", &files, &["--engine", "native"]);
    let text = String::from_utf8_lossy(&output.stdout).to_string();
    let line = |start: &str| {
        text.lines()
            .find(|line| line.trim_start().starts_with(start))
            .unwrap_or_else(|| panic!("no line {start}: {text}"))
            .to_string()
    };
    let small = line("✗ os[1].cs[1].small: expected Holds, got Counterexample");
    assert!(
        small.ends_with("  cell.tal[outer.tal[main.tal::os]::cs]:16"),
        "{text}"
    );
    let ends = line("✓ os.cs.ends holds");
    assert!(
        ends.ends_with("  cell.tal[outer.tal[main.tal::os]::cs]:20"),
        "{text}"
    );
    assert_eq!(line("0 init"), "  0 init (outer.tal[main.tal::os]:7)");
    assert_eq!(
        line("1 os[1].up(1)"),
        "  1 os[1].up(1) (outer.tal[main.tal::os]:9)"
    );
    assert!(line("✓ types and ranges hold").ends_with("  main.tal:12"));
    for cut in [
        " main.tal::",
        "(main.tal::",
        " outer.tal[main.tal::os]::cs]",
    ] {
        assert!(!text.contains(cut), "{cut}: {text}");
    }
    let output = talia("mapidx-place", &files, &["--engine", "native", "--json"]);
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let job = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .find(|job| job["property"] == "os[1].cs[1].small")
        .unwrap_or_else(|| panic!("{report}"));
    let file = |value: &serde_json::Value| value["file"].as_str().unwrap().to_string();
    let place = file(&job["source"]);
    assert!(place.starts_with("cell.tal[outer.tal["), "{place}");
    assert!(place.ends_with("main.tal::os]::cs]"), "{place}");
    assert_eq!(job["source"]["line"], 16);
    let step = file(&job["trace"]["steps"][1]["action"]["source"]);
    assert!(step.starts_with("outer.tal["), "{step}");
    assert!(step.ends_with("main.tal::os]"), "{step}");
}

mod tool_tlc {
    use super::*;

    #[test]
    fn an_indexed_mapped_instance_inside_an_indexed_instance_has_its_jobs() {
        let test = "an_indexed_mapped_instance_inside_an_indexed_instance_has_its_jobs";
        let cell = cell();
        let hand_entry = nested_hand();
        let mut wrong = Vec::new();
        for arguments in engines(test) {
            let engine = arguments[1];
            let mut arguments = arguments.to_vec();
            if engine == "symbolic" {
                arguments.extend(["--length", "8"]);
            }
            let arguments = arguments.as_slice();
            for (bad, stuck) in [(9, 9), (3, 9), (9, 3)] {
                let label = format!("{engine} nested bad={bad} stuck={stuck}");
                let module = outer(bad, stuck, false);
                let indexed = run(
                    &format!("mapidx-{engine}-nested-{bad}-{stuck}"),
                    &[
                        ("main.tal", NESTED),
                        ("outer.tal", &module),
                        ("cell.tal", &cell),
                    ],
                    arguments,
                );
                let module = outer(bad, stuck, true);
                let hand = run(
                    &format!("mapidx-{engine}-nested-hand-{bad}-{stuck}"),
                    &[
                        ("main.tal", &hand_entry),
                        ("outer.tal", &module),
                        ("cell.tal", &cell),
                    ],
                    arguments,
                );
                if hand.len() != 12 {
                    wrong.push(format!("{label}: the hand jobs are {hand:?}"));
                }
                assert_twin(
                    &mut wrong,
                    &label,
                    &indexed,
                    &hand,
                    "os.cs",
                    "o1.c1",
                    "os[1].cs[1]",
                    (bad == 3, stuck == 3),
                );
            }
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }

    #[test]
    fn an_indexed_mapped_instance_has_the_jobs_of_one_mapped_instance_per_index() {
        let test = "an_indexed_mapped_instance_has_the_jobs_of_one_mapped_instance_per_index";
        let cell = cell();
        let mut wrong = Vec::new();
        for arguments in engines(test) {
            let engine = arguments[1];
            for (bad, stuck) in [(9, 9), (1, 9), (9, 1)] {
                let label = format!("{engine} bad={bad} stuck={stuck}");
                let entry = flat(bad, stuck, false, "  check cs.small, cs.grows, cs.ends\n");
                let indexed = run(
                    &format!("mapidx-{engine}-indexed-{bad}-{stuck}"),
                    &[("main.tal", &entry), ("cell.tal", &cell)],
                    arguments,
                );
                let names = "c0.small, c1.small, c0.grows, c1.grows, c0.ends, c1.ends";
                let entry = flat(bad, stuck, true, &format!("  check {names}\n"));
                let hand = run(
                    &format!("mapidx-{engine}-hand-{bad}-{stuck}"),
                    &[("main.tal", &entry), ("cell.tal", &cell)],
                    arguments,
                );
                if hand.len() != 6 {
                    wrong.push(format!("{label}: the hand jobs are {hand:?}"));
                }
                assert_twin(
                    &mut wrong,
                    &label,
                    &indexed,
                    &hand,
                    "cs",
                    "c1",
                    "cs[1]",
                    (bad == 1, stuck == 1),
                );
            }
        }
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }
}
