use super::second_audit::talia;
use super::*;
use crate::support;

fn cell() -> String {
    CELL.replace("eventually { n >= 1 }", "eventually { n == 1 }")
}

fn mapped_cell() -> String {
    format!(
        "{}\nstep {{\n  choose {{\n    inc\n    next {{}}\n  }}\n}}\n",
        cell()
    )
}

const MAPPED: &str = "use cell

state xs[0..2]: Int

init { xs |-> 0 }

action up(i: Int) {
  require i in 0..2 && xs[i] < 2
  next { xs'[i] = if i == 2 { xs[i] + 3 } else { xs[i] + 1 } }
}

inst cs[i in 0..2] = cell(id = i, bad = 9, stuck = 9) maps { n = xs[i] }

step {
  choose {
    choose i in 0..2 { up(i) }
    next {}
  }
}

spec main {
  fair up
  check cs.small, cs.grows, cs.ends
}
";

const OUTER: &str = "use cell

param base: Int

inst bs[j in 0..1] = cell(id = base + j, bad = 3, stuck = 9)

pub action go { choose j in 0..1 { bs[j].inc } }
";

const NESTED: &str = "use outer

inst os[i in 0..1] = outer(base = 2 * i)

step {
  choose {
    choose i in 0..1 { os[i].go }
    next {}
  }
}

spec main {
  fair os[i].go
}
";

struct Model {
    name: &'static str,
    files: Vec<(&'static str, String)>,
    named: &'static str,
    last_call: &'static str,
}

fn models() -> Vec<Model> {
    vec![
        Model {
            name: "plain",
            files: vec![
                ("main.tal", indexed("set.of(0, 1, 2)", 2, 9, "")),
                ("cell.tal", cell()),
            ],
            named: "cs[2]",
            last_call: "cs[2].inc",
        },
        Model {
            name: "maps",
            files: vec![("main.tal", MAPPED.into()), ("cell.tal", mapped_cell())],
            named: "cs[2]",
            last_call: "up(2)",
        },
        Model {
            name: "nested",
            files: vec![
                ("main.tal", NESTED.into()),
                ("outer.tal", OUTER.into()),
                ("cell.tal", cell()),
            ],
            named: "os[1].bs[1]",
            last_call: "os[1].bs[1].inc",
        },
    ]
}

fn assert_names(label: &str, arguments: &[&str]) {
    let mut wrong = Vec::new();
    for model in models() {
        let files = model
            .files
            .iter()
            .map(|(file, text)| (*file, text.as_str()))
            .collect::<Vec<_>>();
        let name = format!("names-{label}-{}", model.name);
        let jobs = run(&name, &files, arguments);
        let expected = ["ends", "grows", "small"].map(|p| format!("{}.{p}", model.named));
        if jobs.keys().collect::<Vec<_>>() != expected.iter().collect::<Vec<_>>() {
            wrong.push(format!("{name}: the jobs are {jobs:?}"));
            continue;
        }
        for (property, result) in &jobs {
            if result.actual != "Counterexample" {
                wrong.push(format!("{name} {property}: {result:?}"));
            }
            let last = result.calls.last().map(String::as_str).unwrap_or("");
            if !property.ends_with(".ends") && last != model.last_call {
                wrong.push(format!("{name} {property}: trace {:?}", result.calls));
            }
        }
        let output = talia(&name, &files, arguments);
        let text = String::from_utf8_lossy(&output.stdout);
        let mut failures = text_failures(&text);
        failures.sort_unstable_by_key(|(verdict, _)| *verdict);
        let verdicts =
            expected.map(|property| format!("{property}: expected Holds, got Counterexample"));
        if failures.len() != verdicts.len()
            || !failures
                .iter()
                .zip(&verdicts)
                .all(|((verdict, replay), expected)| {
                    verdict.split("  ").next() == Some(expected.as_str())
                        && replay.as_slice() == [expected.split_once(": ").unwrap().0]
                })
        {
            wrong.push(format!(
                "{name}: wrong failed verdicts or replay names:\n{text}"
            ));
        }
    }
    assert!(wrong.is_empty(), "{arguments:?}:\n{}", wrong.join("\n"));
}

fn text_failures(text: &str) -> Vec<(&str, Vec<&str>)> {
    let mut failures: Vec<(&str, Vec<&str>)> = Vec::new();
    let mut failure = None;
    for line in text.lines().map(str::trim_start) {
        if let Some(verdict) = line.strip_prefix("✗ ") {
            failures.push((verdict, Vec::new()));
            failure = Some(failures.len() - 1);
        } else if line.starts_with("✓ ") {
            failure = None;
        } else if let Some(index) = failure
            && (line.starts_with("trace replayed: ") || line.starts_with("lasso replayed: "))
        {
            failures[index]
                .1
                .push(line.rsplit_once(" breaks ").map_or(line, |(_, name)| name));
        }
    }
    failures
}

#[test]
fn each_failing_indexed_job_names_its_index_on_native() {
    assert_names("native-1", &["--engine", "native", "--workers", "1"]);
    assert_names("native-2", &["--engine", "native", "--workers", "2"]);
    assert_names(
        "native-parity",
        &["--engine", "native", "--workers", "2", "--tlc-parity"],
    );
}

#[test]
fn each_failing_indexed_job_names_its_index_on_z3() {
    let test = "each_failing_indexed_job_names_its_index_on_z3";
    if support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test) {
        return;
    }
    assert_names("z3", &["--engine", "symbolic", "--length", "8"]);
}

#[test]
fn the_library_report_names_the_index() {
    use talia::{backend, check, explore, modules};
    for model in models() {
        let sources = model
            .files
            .iter()
            .map(|(file, text)| (file.to_string(), text.clone()))
            .collect::<BTreeMap<_, _>>();
        let provider = modules::FileMapProvider::new(sources).unwrap();
        let loaded = modules::load(&provider, "main.tal").unwrap();
        let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        let report = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        let mut names = report
            .jobs
            .iter()
            .filter(|job| job.property != "<structural>")
            .map(|job| {
                let name = job.index_name.clone().unwrap_or_default();
                assert_ne!(name, job.property, "{}: {job:?}", model.name);
                name
            })
            .collect::<Vec<_>>();
        names.sort();
        let expected = ["ends", "grows", "small"].map(|p| format!("{}.{p}", model.named));
        assert_eq!(names, expected, "{}", model.name);
        let json: serde_json::Value = serde_json::from_str(&report.json()).unwrap();
        let mut shown = json["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|job| job["property"].as_str().unwrap().to_string())
            .filter(|property| property != "<structural>")
            .collect::<Vec<_>>();
        shown.sort();
        assert_eq!(shown, expected, "{}", model.name);
    }
}

#[test]
fn the_name_of_a_failing_indexed_job_selects_its_job() {
    let mut wrong = Vec::new();
    for model in models() {
        let files = model
            .files
            .iter()
            .map(|(file, text)| (*file, text.as_str()))
            .collect::<Vec<_>>();
        for property in ["small", "grows"] {
            let shown = format!("{}.{property}", model.named);
            let name = format!("names-select-{}-{property}", model.name);
            let arguments = ["--engine", "native", "--workers", "2", "--property", &shown];
            let jobs = run(&name, &files, &arguments);
            let selected = jobs
                .iter()
                .filter(|(_, result)| result.reason != "not selected")
                .map(|(job, _)| job)
                .collect::<Vec<_>>();
            if selected != [&shown] {
                wrong.push(format!("{name}: the jobs are {jobs:?}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    let model = &models()[2];
    let files = model
        .files
        .iter()
        .map(|(file, text)| (*file, text.as_str()))
        .collect::<Vec<_>>();
    let arguments = ["--engine", "native", "--property", "os[1].bs[1].nope"];
    let output = talia("names-select-unknown", &files, &arguments);
    let text = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{text}");
    assert!(
        text.contains("os.bs.small, os[<index>].bs[<index>].ends"),
        "{text}"
    );
}

mod tool_apalache {
    use super::*;

    #[test]
    fn a_failing_indexed_job_names_its_index_on_apalache() {
        let test = "a_failing_indexed_job_names_its_index_on_apalache";
        if support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test) {
            return;
        }
        let (entry, cell) = (indexed("set.of(0, 1, 2)", 2, 9, ""), cell());
        let jobs = run(
            "names-apalache",
            &[("main.tal", &entry), ("cell.tal", &cell)],
            &["--engine", "apalache", "--length", "3"],
        );
        assert_eq!(jobs["cs[2].small"].actual, "Counterexample", "{jobs:?}");
        for (property, result) in &jobs {
            assert!(
                result.actual != "Counterexample" || property.starts_with("cs[2]."),
                "{jobs:?}"
            );
        }
    }
}

mod tool_tlc {
    use super::*;

    #[test]
    fn each_failing_indexed_job_names_its_index_on_tlc() {
        let test = "each_failing_indexed_job_names_its_index_on_tlc";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        let tlc = [
            "--engine",
            "tlc",
            "--workers",
            "2",
            "--memory-limit",
            "3000",
        ];
        assert_names("tlc", &tlc);
    }

    #[test]
    fn a_comparison_of_tlc_and_native_names_the_index_on_both_sides() {
        let test = "a_comparison_of_tlc_and_native_names_the_index_on_both_sides";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test) {
            return;
        }
        let (entry, cell) = (indexed("set.of(0, 1, 2)", 2, 9, ""), cell());
        let files = [("main.tal", entry.as_str()), ("cell.tal", cell.as_str())];
        let arguments = ["--engine", "parity", "--memory-limit", "3000", "--json"];
        let output = talia("names-parity", &files, &arguments);
        let report: serde_json::Value = serde_json::from_slice(&output.stdout)
            .unwrap_or_else(|e| panic!("{e}: {}", String::from_utf8_lossy(&output.stderr)));
        let mut names = report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|job| job["property"] != "<structural>")
            .map(|job| {
                format!(
                    "{} {} {}",
                    job["engine"].as_str().unwrap(),
                    job["property"].as_str().unwrap(),
                    job["actual"].as_str().unwrap()
                )
            })
            .collect::<Vec<_>>();
        names.sort();
        assert_eq!(
            names,
            [
                "native cs[2].ends Counterexample",
                "native cs[2].grows Counterexample",
                "native cs[2].small Counterexample",
                "tlc cs[2].ends Counterexample",
                "tlc cs[2].grows Counterexample",
                "tlc cs[2].small Counterexample",
            ],
            "{report}"
        );
        assert_eq!(
            report["comparison"]["engines_disagree_count"], 0,
            "{report}"
        );
    }
}
