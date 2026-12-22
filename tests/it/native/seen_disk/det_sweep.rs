use serde_json::Value;
use std::collections::BTreeMap;
use std::process::Command;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

struct Model {
    name: &'static str,
    path: &'static str,
    scenario: &'static str,
    probe_cap: Option<u64>,
    levels: &'static [usize],
    past_end: bool,
    stop_at_first: bool,
}

const MODELS: [Model; 7] = [
    Model {
        name: "liveness+constraint ewd998",
        path: "examples/public/ports/ewd998/model.tal",
        scenario: "async_termination_detection",
        probe_cap: None,
        levels: &[3, 9],
        past_end: true,
        stop_at_first: false,
    },
    Model {
        name: "constraint+temporal tcp",
        path: "examples/public/ports/tcp/model.tal",
        scenario: "mctcp",
        probe_cap: None,
        levels: &[4],
        past_end: true,
        stop_at_first: false,
    },
    Model {
        name: "symmetry FlashProtocol",
        path: "examples/public/ports/FlashProtocol/model.tal",
        scenario: "mc_flash_with_mutex",
        probe_cap: None,
        levels: &[3],
        past_end: true,
        stop_at_first: false,
    },
    Model {
        name: "wide level CoffeeCan 100 beans",
        path: "examples/public/ports/CoffeeCan/model.tal",
        scenario: "coffee_can_100_beans",
        probe_cap: None,
        levels: &[0],
        past_end: true,
        stop_at_first: false,
    },
    Model {
        name: "deep narrow LeastCircularSubstring small",
        path: "examples/public/ports/LeastCircularSubstring/model.tal",
        scenario: "small",
        probe_cap: None,
        levels: &[40],
        past_end: true,
        stop_at_first: false,
    },
    Model {
        name: "violation MissionariesAndCannibals",
        path: "examples/public/ports/MissionariesAndCannibals/scenarios.tal",
        scenario: "three_and_three",
        probe_cap: None,
        levels: &[5],
        past_end: true,
        stop_at_first: true,
    },
    Model {
        name: "wide level with a violation (u3_wide)",
        path: "tests/fixtures/seen_disk/u3_wide.tal",
        scenario: "",
        probe_cap: None,
        levels: &[1],
        past_end: true,
        stop_at_first: true,
    },
];

struct Out {
    code: Option<i32>,
    report: Value,
    stderr: String,
}

fn command(model: &Model, mode: &str, extra: &[String]) -> Vec<String> {
    let mut args: Vec<String> = ["check", model.path]
        .iter()
        .map(|s| s.to_string())
        .collect();
    if !model.scenario.is_empty() {
        args.extend(["--scenario".to_string(), model.scenario.to_string()]);
    }
    args.extend(
        [
            "--json",
            "--engine",
            "native",
            "--no-assumption-check",
            "--deterministic",
            mode,
            "--memory-limit",
            "2048",
            "--timeout",
            "120",
        ]
        .iter()
        .map(|s| s.to_string()),
    );
    args.extend(extra.iter().cloned());
    args
}

fn run(args: &[String]) -> Out {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(args)
        .current_dir(env!("CARGO_MANIFEST_DIR"))
        .env_remove("TALIA_TEST_SPILL_AT_STATES")
        .env_remove("TALIA_TEST_SEEN_AT_STATES")
        .env_remove("TALIA_TEST_CLAIM_STAGGER_US")
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    let report = serde_json::from_str(&text).unwrap_or(Value::String(format!("NOT JSON: {text}")));
    Out {
        code: output.status.code(),
        report,
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

fn clean(value: &Value) -> Value {
    fn walk(value: &Value, top: bool) -> Value {
        match value {
            Value::Object(map) => Value::Object(
                map.iter()
                    .filter(|(key, _)| {
                        key.as_str() != "elapsed_ms" && !(top && key.as_str() == "optimize")
                    })
                    .map(|(key, value)| (key.clone(), walk(value, false)))
                    .collect(),
            ),
            Value::Array(items) => {
                Value::Array(items.iter().map(|item| walk(item, false)).collect())
            }
            other => other.clone(),
        }
    }
    walk(value, true)
}

fn answers(report: &Value) -> Value {
    Value::Array(
        report["jobs"]
            .as_array()
            .map(|jobs| {
                jobs.iter()
                    .map(|job| {
                        serde_json::json!([
                            job["scenario"],
                            job["property"],
                            job["actual"],
                            job["states"],
                            job["transitions"]
                        ])
                    })
                    .collect()
            })
            .unwrap_or_default(),
    )
}

fn level_ends(model: &Model, mode: &str) -> Vec<u64> {
    let log = std::env::temp_dir().join(format!(
        "talia-det-sweep-{}-{}-{}.jsonl",
        std::process::id(),
        model.scenario,
        mode.trim_start_matches('-')
    ));
    let mut extra = vec![
        "--workers".to_string(),
        "1".to_string(),
        "--engine-log".to_string(),
        log.to_str().unwrap().to_string(),
    ];
    if let Some(cap) = model.probe_cap {
        extra.extend(["--max-states".to_string(), cap.to_string()]);
    }
    run(&command(model, mode, &extra));
    let text = std::fs::read_to_string(&log).unwrap_or_default();
    let _ = std::fs::remove_file(&log);
    text.lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .filter(|event| event["event"] == "level")
        .filter_map(|event| event["states"].as_u64())
        .collect()
}

struct Case {
    label: String,
    args: Vec<String>,
}

fn cases(model: &Model, mode: &str, ends: &[u64]) -> Vec<Case> {
    let mut found = vec![];
    let mut add = |label: String, extra: Vec<String>| {
        found.push(Case {
            label,
            args: command(model, mode, &extra),
        })
    };
    let max = |n: u64| vec!["--max-states".to_string(), n.to_string()];
    for &level in model.levels {
        if level >= ends.len() {
            continue;
        }
        let (before, end) = (if level == 0 { 0 } else { ends[level - 1] }, ends[level]);
        add(format!("inside level {level}"), max((before + end) / 2));
        add(format!("end of level {level}"), max(end));
    }
    if model.past_end {
        add(
            "past the end".into(),
            max(ends.last().copied().unwrap_or(0) + 1000),
        );
    }
    if model.stop_at_first {
        add("stop-at-first".into(), vec!["--stop-at-first".into()]);
        if let Some(&end) = ends.get(model.levels[0]) {
            let mut extra = max(end);
            extra.push("--stop-at-first".into());
            add("stop-at-first at a level end".into(), extra);
        }
    }
    found
}

fn check_case(model: &Model, mode: &str, case: &Case) -> Vec<String> {
    let mut failures = vec![];
    let show = |args: &[String]| format!("talia {}", args.join(" "));
    let mut references: Vec<Out> = vec![];
    for (arm, more) in [
        ("default", &[][..]),
        ("switch", &["--disable-opt", "deterministic-at-once"][..]),
    ] {
        let with = |workers: &str| {
            let mut args = case.args.clone();
            args.extend(["--workers".to_string(), workers.to_string()]);
            args.extend(more.iter().map(|s| s.to_string()));
            args
        };
        let fail = |what: &str, args: &[String], out: &Out| {
            format!(
                "{} [{mode}] {} ({arm}): {what}\n  command: {}\n  exit {:?}; stderr tail: {}",
                model.name,
                case.label,
                show(args),
                out.code,
                out.stderr.lines().last().unwrap_or("")
            )
        };
        let reference_args = with("1");
        let reference = run(&reference_args);
        if !matches!(reference.report, Value::Object(_)) {
            failures.push(fail(
                "the first run gave no report",
                &reference_args,
                &reference,
            ));
            return failures;
        }
        for (workers, repeat) in [
            ("1", 2),
            ("2", 1),
            ("2", 2),
            ("4", 1),
            ("4", 2),
            ("8", 1),
            ("8", 2),
        ] {
            let args = with(workers);
            let out = run(&args);
            if out.code != reference.code {
                failures.push(fail(
                    &format!(
                        "exit code {:?} at {workers} workers (repeat {repeat}), {:?} at 1 worker",
                        out.code, reference.code
                    ),
                    &args,
                    &out,
                ));
            } else if clean(&out.report) != clean(&reference.report) {
                let (a, b) = (clean(&out.report), clean(&reference.report));
                failures.push(fail(
                    &format!(
                        "the output differs from 1 worker at {workers} workers (repeat {repeat}); jobs: {} against {}; incomplete: {} against {}",
                        answers(&a), answers(&b), a["incomplete"], b["incomplete"]
                    ),
                    &args,
                    &out,
                ));
            }
        }
        references.push(reference);
    }
    if references[1].code != references[0].code
        || answers(&references[1].report) != answers(&references[0].report)
    {
        failures.push(format!(
            "{} [{mode}] {}: the answers of the switch differ from the default: {} against {}",
            model.name,
            case.label,
            answers(&references[1].report),
            answers(&references[0].report)
        ));
    }
    failures
}

#[test]
fn deterministic_runs_that_stop_at_a_bound_agree_across_workers_and_with_the_sorted_protocol() {
    let mut all: Vec<(&Model, &str, Case)> = vec![];
    let ends: Vec<(usize, &str, Vec<u64>)> = std::thread::scope(|scope| {
        let handles: Vec<_> = MODELS
            .iter()
            .enumerate()
            .flat_map(|(index, model)| {
                ["--exact", "--fingerprint"]
                    .map(|mode| scope.spawn(move || (index, mode, level_ends(model, mode))))
            })
            .collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    });
    for (index, mode, ends) in &ends {
        let model = &MODELS[*index];
        assert!(
            !ends.is_empty(),
            "{} [{mode}]: the first run has no level event in its engine log",
            model.name
        );
        for case in cases(model, mode, ends) {
            all.push((model, mode, case));
        }
    }
    let next = AtomicUsize::new(0);
    let failures = Mutex::new(BTreeMap::<usize, Vec<String>>::new());
    std::thread::scope(|scope| {
        for _ in 0..6 {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    let Some((model, mode, case)) = all.get(index) else {
                        break;
                    };
                    let found = check_case(model, mode, case);
                    if !found.is_empty() {
                        failures.lock().unwrap().insert(index, found);
                    }
                }
            });
        }
    });
    let failures = failures.into_inner().unwrap();
    assert!(
        failures.is_empty(),
        "{} of {} cases failed:\n{}",
        failures.len(),
        all.len(),
        failures
            .values()
            .flatten()
            .cloned()
            .collect::<Vec<_>>()
            .join("\n")
    );
}
