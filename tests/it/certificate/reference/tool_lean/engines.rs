use super::*;

const ENGINES: [(&str, &[&str]); 4] = [
    (
        "native, 4 workers",
        &["--engine", "native", "--workers", "4"],
    ),
    ("TLC", &["--engine", "tlc"]),
    ("Apalache", &["--engine", "apalache"]),
    ("Z3", &["--engine", "symbolic"]),
];

const MODELS: [&str; 5] = [
    "tests/fixtures/certificate/counter.tal",
    "tests/fixtures/certificate/stopped.tal",
    "tests/fixtures/certificate/indexed/main.tal",
    "tests/fixtures/bounded/deadlock_three.tal",
    "tests/self/result_logic/repros/assert_deeper.tal",
];

const FLOORS: [usize; 4] = [11, 11, 9, 6];

fn engine_ready(engine: &str, test: &str) -> bool {
    match engine {
        "TLC" => !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test),
        "Apalache" => {
            !support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test)
        }
        "Z3" => !support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test),
        _ => true,
    }
}

fn models() -> Vec<String> {
    match std::env::var_os("TALIA_CERT_ENGINE_MODELS") {
        Some(file) => std::fs::read_to_string(file)
            .unwrap()
            .lines()
            .map(str::trim)
            .filter(|line| !line.is_empty())
            .map(str::to_string)
            .collect(),
        None => MODELS.iter().map(|model| model.to_string()).collect(),
    }
}

fn one_engine(bin: &Path, folder: &Path, engine: usize, at: usize, model: &str) -> Events {
    let (name, options) = ENGINES[engine];
    let mut out = Events::new();
    let reference = run_reference(bin, Path::new(model));
    if reference.failed.is_some() || reference.all.is_some() {
        event(
            &mut out,
            "MODEL that the reference does not read",
            format!("{model}: {:?}{:?}", reference.failed, reference.all),
        );
        return out;
    }
    let report = match talia_report_with(Path::new(model), options) {
        Ok(report) => report,
        Err(why) => {
            event(
                &mut out,
                format!("talia gives no report: {name}"),
                format!("{model}: {why}"),
            );
            return out;
        }
    };
    let path = folder.join(format!("report-{engine}-{at}.json"));
    std::fs::write(&path, report.to_string()).unwrap();
    let lines = match check_traces(bin, Path::new(model), &path) {
        Ok(lines) => lines,
        Err(why) => {
            event(
                &mut out,
                format!("TRACE the Lean check gives no result: {name}"),
                format!("{model}: {why}"),
            );
            return out;
        }
    };
    for line in lines {
        let detail = format!("{model}: {} ({}): {}", line.job, line.actual, line.answer);
        if line.engine != options[1] {
            event(
                &mut out,
                format!("TRACE LINE of another engine: {name}"),
                format!("{detail}: {}", line.engine),
            );
        } else if line.answer == "accepted" {
            event(&mut out, format!("trace accepted: {name}"), detail);
        } else if line.answer.starts_with("rejected(") {
            event(
                &mut out,
                format!("TRACE REJECTED by the Lean check: {name}"),
                detail,
            );
        } else {
            let category = coverage_reason(&line.job, line.class.as_deref(), &reference);
            event(&mut out, format!("{category}: {name}"), detail);
        }
    }
    out
}

#[test]
fn the_traces_of_each_engine_are_checked() {
    let test = "the_traces_of_each_engine_are_checked";
    let Some(bin) = reference_for(test) else {
        return;
    };
    let engines: Vec<usize> = (0..ENGINES.len())
        .filter(|engine| engine_ready(ENGINES[*engine].0, test))
        .collect();
    let models = models();
    let folder = out_folder("engines");
    let items: Vec<(usize, usize, &str)> = engines
        .iter()
        .flat_map(|engine| {
            models
                .iter()
                .enumerate()
                .map(move |(at, model)| (*engine, at, model.as_str()))
        })
        .collect();
    let all = parallel(&items, 4, |(engine, at, model)| {
        one_engine(&bin, &folder, *engine, *at, model)
    });
    let (text, counts) = table(&all, models.len());
    let text = format!(
        "the traces of the engines (check 4 of the counterexample certificate): {} models, engines {:?}\n{}",
        models.len(),
        engines
            .iter()
            .map(|engine| ENGINES[*engine].0)
            .collect::<Vec<_>>(),
        text.split_once('\n').map_or("", |(_, rest)| rest)
    );
    let mut details: Vec<String> = all
        .iter()
        .flatten()
        .map(|(category, detail)| format!("{category}\t{detail}"))
        .collect();
    details.sort();
    let details_path = folder.join("details.txt");
    std::fs::write(&details_path, details.join("\n") + "\n").unwrap();
    eprintln!("{text}(details: {})", details_path.display());
    let findings = counts
        .iter()
        .filter(|(category, _)| category.chars().next().is_some_and(char::is_uppercase))
        .map(|(_, count)| count)
        .sum::<usize>();
    assert_eq!(findings, 0, "findings of the engines\n{text}");
    for engine in engines {
        let (name, _) = ENGINES[engine];
        let accepted = count(&counts, &format!("trace accepted: {name}"));
        assert!(
            accepted >= FLOORS[engine],
            "{name}: traces accepted {accepted} < {}\n{text}",
            FLOORS[engine]
        );
    }
}

#[test]
fn a_counterexample_to_induction_is_out_of_coverage() {
    let test = "a_counterexample_to_induction_is_out_of_coverage";
    let Some(bin) = reference_for(test) else {
        return;
    };
    if !engine_ready("Z3", test) {
        return;
    }
    let folder = out_folder("induction");
    let entry = "tests/fixtures/certificate/counter.tal";
    let report = talia_report_with(
        Path::new(entry),
        &["--engine", "symbolic", "--inductive", "small"],
    )
    .unwrap();
    let path = folder.join("symbolic.json");
    std::fs::write(&path, report.to_string()).unwrap();
    let lines = check_traces(&bin, Path::new(entry), &path).unwrap();
    let got: Vec<String> = lines
        .iter()
        .map(|line| format!("{} {} {}", line.job, line.actual, line.answer))
        .collect();
    assert_eq!(
        got,
        [
            "small NotInductive out(induction: a counterexample to induction (--inductive) is not \
          in this check)"
        ],
        "{report}"
    );
}

#[test]
fn a_stutter_step_of_z3_is_left_out() {
    let test = "a_stutter_step_of_z3_is_left_out";
    let Some(bin) = reference_for(test) else {
        return;
    };
    if !engine_ready("Z3", test) {
        return;
    }
    let folder = out_folder("stutter");
    let entry = "tests/fixtures/certificate/counter.tal";
    let report = talia_report_with(Path::new(entry), &["--engine", "symbolic"]).unwrap();
    let native = talia_report(Path::new(entry)).unwrap();
    let with_step = |report: &Value, name: &str, changes: Value| {
        let mut report = report.clone();
        let job = report["jobs"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|job| job["property"] == "small")
            .unwrap();
        let steps = job["trace"]["steps"].as_array_mut().unwrap();
        let mut step = steps[1].clone();
        step["action"]["name"] = name.into();
        step["action"]["call"] = name.into();
        step["action"]["arguments"] = Value::Array(vec![]);
        step["changes"] = changes;
        steps.insert(2, step);
        report
    };
    let same = serde_json::json!([{ "path": "x", "before": 1, "after": 1 }]);
    let cases = [
        ("as-written", report.clone(), "accepted"),
        (
            "stutter",
            with_step(&report, "stutter", Value::Array(vec![])),
            "accepted",
        ),
        (
            "named-no-change",
            with_step(&report, "up", Value::Array(vec![])),
            "rejected(step 2 is not a step of the model from state 1)",
        ),
        (
            "stutter-with-a-change",
            with_step(&report, "stutter", same),
            "rejected(step 2 is not a step of the model from state 1)",
        ),
        (
            "stutter-in-a-native-trace",
            with_step(&native, "stutter", Value::Array(vec![])),
            "rejected(step 2 is not a step of the model from state 1)",
        ),
    ];
    let mut failures = Vec::new();
    for (case, report, wanted) in cases {
        let path = folder.join(format!("{case}.json"));
        std::fs::write(&path, report.to_string()).unwrap();
        let lines = check_traces(&bin, Path::new(entry), &path).unwrap();
        let got = lines
            .iter()
            .find(|line| line.job == "small")
            .map_or("no line for small".to_string(), |line| line.answer.clone());
        eprintln!("{case}: {got}");
        if got != wanted {
            failures.push(format!("{case}: wanted {wanted}, got {got}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn an_imported_spec_is_out_of_coverage() {
    let Some(bin) = reference_for("an_imported_spec_is_out_of_coverage") else {
        return;
    };
    let folder = out_folder("imported");
    let entry = Path::new("tests/fixtures/certificate/imported/Counter.tla");
    let ran = run(
        Command::new(env!("CARGO_BIN_EXE_talia"))
            .args(["check", "--json", "--engine", "native", "--workers", "1"])
            .arg(entry)
            .args(["--experimental", "tla-import"]),
        Duration::from_secs(180),
    );
    let report: Value = serde_json::from_str(&ran.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}{}", ran.stdout, ran.stderr));
    assert!(report["tla_names"].is_array(), "{report}");
    assert!(
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .any(|job| job["actual"] == "Counterexample"),
        "{report}"
    );
    let path = folder.join("report.json");
    std::fs::write(&path, &ran.stdout).unwrap();
    let lines = check_traces(&bin, entry, &path).unwrap();
    assert!(!lines.is_empty(), "{report}");
    for line in &lines {
        assert_eq!(
            line.answer,
            "out(import: a trace of a .tla spec that talia imported is not in this check)",
            "{}",
            line.job
        );
        assert_eq!(line.engine, "native");
    }
}
