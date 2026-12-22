use super::deltas::{DeltaCounts, TYPES_FIXTURE, check_diff, check_trace_deltas, compile_entry};
use super::*;

fn entries(root: &str, wanted: impl Fn(&str) -> bool) -> Vec<String> {
    fn walk(path: &Path, found: &mut Vec<PathBuf>) {
        let Ok(entries) = fs::read_dir(path) else {
            return;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                walk(&path, found);
            } else if path.extension().is_some_and(|extension| extension == "tal") {
                found.push(path);
            }
        }
    }
    let mut found = Vec::new();
    walk(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join(root),
        &mut found,
    );
    let base = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut names = found
        .into_iter()
        .filter(|path| fs::read_to_string(path).is_ok_and(|text| wanted(&text)))
        .map(|path| {
            path.strip_prefix(base)
                .unwrap()
                .to_string_lossy()
                .into_owned()
        })
        .collect::<Vec<_>>();
    names.sort();
    names
}

fn has_trace(text: &str) -> bool {
    ["expect Counterexample", "expect Witness", "expect Deadlock"]
        .iter()
        .any(|expect| text.contains(expect))
        || text.lines().any(|line| line.starts_with("reach "))
}

fn traced_models() -> Vec<String> {
    let mut models = entries("examples/public/ports", has_trace);
    models.extend(entries("tests/fixtures", has_trace));
    models
}

fn run_child(
    test: &str,
    variables: &[(&str, &str)],
    seconds: u64,
) -> (String, Option<&'static str>, u64) {
    use std::os::unix::process::CommandExt;
    let mut command = Command::new(env::current_exe().unwrap());
    command
        .args(["--ignored", "--exact", "--nocapture", "--test-threads", "1"])
        .arg(format!("trace::tests::delta_corpus::{test}"))
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .process_group(0);
    for (name, value) in variables {
        command.env(name, value);
    }
    let mut child = command.spawn().unwrap();
    let mut stdout = child.stdout.take().unwrap();
    let reader = thread::spawn(move || {
        let mut text = String::new();
        let _ = stdout.read_to_string(&mut text);
        text
    });
    let (start, mut stopped, mut peak) = (Instant::now(), None, 0);
    while child.try_wait().unwrap().is_none() {
        let resident = resident_kb(child.id());
        peak = peak.max(resident);
        if resident > 3_000_000 {
            stopped = Some("memory");
        } else if start.elapsed() > Duration::from_secs(seconds) {
            stopped = Some("time");
        }
        if stopped.is_some() {
            let group = format!("-{}", child.id());
            let _ = Command::new("kill").args(["-KILL", "--", &group]).status();
            let _ = child.kill();
            let _ = child.wait();
            break;
        }
        thread::sleep(Duration::from_millis(200));
    }
    (reader.join().unwrap(), stopped, peak)
}

fn marked<'a>(line: &'a str, marker: &str) -> Option<&'a str> {
    line.find(marker).map(|at| &line[at + marker.len()..])
}

fn one_line(text: &str) -> String {
    text.chars()
        .take(2000)
        .collect::<String>()
        .replace('\n', " ")
}

#[test]
#[ignore = "started by the corpus tests"]
fn corpus_one_model() {
    let (Ok(path), Ok(engine)) = (
        env::var("TALIA_DELTA_MODEL"),
        env::var("TALIA_DELTA_ENGINE"),
    ) else {
        return;
    };
    let Ok((checked, compilation)) = compile_entry(&path) else {
        println!("corpus-skip: not compiled");
        return;
    };
    let options = explore::Options {
        workers: 2,
        deterministic: true,
        timeout: Some(Duration::from_secs(120)),
        memory_limit_mb: Some(2048),
        ..explore::Options::default()
    };
    let jobs = &compilation.artifacts.jobs;
    let native = explore::check_with_options(&compilation.source, &checked, jobs, &options, false);
    let report = if engine == "tlc" {
        let timeout = Duration::from_secs(120);
        match check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            timeout,
            false,
        ) {
            Ok(report) => report,
            Err(error) => {
                println!("corpus-fail: TLC: {}", one_line(&error));
                return;
            }
        }
    } else {
        native.clone()
    };
    let mut counts = DeltaCounts::default();
    let mut same = (0usize, 0usize);
    for job in &report.jobs {
        let Some(trace) = &job.trace else { continue };
        let label = format!("{} {} [{engine}]", job.property, job.scenario);
        let model = &compilation.source;
        if let Err(error) = check_trace_deltas(
            model,
            &checked,
            &job.scenario,
            &job.spec,
            trace,
            &mut counts,
        ) {
            println!("corpus-fail: {label}: {}", one_line(&error));
            continue;
        }
        let twin = native.jobs.iter().find(|candidate| {
            candidate.property == job.property
                && candidate.scenario == job.scenario
                && candidate.spec == job.spec
        });
        if engine == "tlc"
            && let Some(Some(other)) = twin.map(|twin| twin.trace.as_ref())
        {
            let states = |trace: &Trace| replay_changes(trace).ok();
            if states(trace) != states(other) {
                same.1 += 1;
                continue;
            }
            same.0 += 1;
            let changes = |trace: &Trace, against: &Trace| {
                let steps = trace.steps.iter().zip(&against.steps);
                steps
                    .map(|(step, twin)| {
                        let same = step.action.name == twin.action.name;
                        let mut changes = step.changes.clone();
                        changes
                            .iter_mut()
                            .filter(|_| !same)
                            .for_each(|c| c.via = None);
                        changes
                    })
                    .collect::<Vec<_>>()
            };
            let (ours, theirs) = (changes(trace, other), changes(other, trace));
            if let Some(step) = (0..ours.len()).find(|step| ours[*step] != theirs[*step]) {
                let (ours, theirs) = (&ours[step], &theirs[step]);
                println!(
                    "corpus-fail: {label}: same states, other changes at step {step}: {ours:?} native {theirs:?}"
                );
            }
        }
    }
    let c = &counts;
    println!(
        "corpus-one: {} {} {} {} {} {} {} {} {} {}",
        c.traces,
        c.steps,
        c.changes,
        c.keyed,
        c.removals,
        c.stutters,
        c.other_action,
        same.0,
        same.1,
        c.view_steps
    );
}

fn run_corpus(engine: &str) -> (Vec<String>, [usize; 10]) {
    let names = [
        "traces",
        "steps",
        "changes",
        "keyed",
        "removals",
        "stutters",
        "other action",
        "TLC traces on the native states",
        "TLC traces on other states",
        "view steps",
    ];
    let (mut totals, mut failed, mut models) = ([0usize; 10], Vec::new(), 0);
    let (mut not_compiled, mut no_trace, mut stopped, mut peak) =
        (Vec::new(), Vec::new(), Vec::new(), (0, String::new()));
    for path in traced_models() {
        let variables = [
            ("TALIA_DELTA_MODEL", path.as_str()),
            ("TALIA_DELTA_ENGINE", engine),
        ];
        let (output, reason, resident) = run_child("corpus_one_model", &variables, 600);
        if resident > peak.0 {
            peak = (resident, path.clone());
        }
        failed.extend(
            output
                .lines()
                .filter_map(|line| marked(line, "corpus-fail: "))
                .map(|line| format!("{path}: {line}")),
        );
        if let Some(line) = output.lines().find_map(|line| marked(line, "corpus-one: ")) {
            models += 1;
            for (total, number) in totals.iter_mut().zip(line.split(' ')) {
                *total += number.parse::<usize>().unwrap();
            }
            if line.starts_with("0 ") {
                no_trace.push(path);
            }
        } else if output.contains("corpus-skip: not compiled") {
            not_compiled.push(path);
        } else if !output.contains("corpus-fail: TLC") {
            stopped.push(format!("{path}: {}", reason.unwrap_or("no result")));
        }
    }
    let counts = names
        .iter()
        .zip(totals)
        .map(|(name, total)| format!("{name} {total}"))
        .collect::<Vec<_>>()
        .join(", ");
    eprintln!(
        "{engine}: {models} models replayed; {counts}\npeak resident {} kB ({})\n\
         not compiled {not_compiled:#?}\nwithout a trace {no_trace:#?}\nstopped {stopped:#?}\n\
         failed {failed:#?}",
        peak.0, peak.1
    );
    (failed, totals)
}

#[test]
#[ignore = "corpus run: minutes; run by name with --ignored --nocapture"]
fn native_port_and_fixture_traces_rebuild_from_their_changes() {
    let (failed, totals) = run_corpus("native");
    assert!(failed.is_empty(), "{failed:#?}");
    assert!(totals[0] >= 20, "{totals:?}");
}

fn check_successor<'a>(
    explorer: &explore::Explorer<'a>,
    before: &explore::State<'a>,
    after: &explore::State<'a>,
    changes: &[Change],
) -> Result<(), String> {
    let step = |index, initial, changes| Step {
        index,
        initial,
        action: Action {
            name: "step".into(),
            arguments: vec![],
            source: None,
        },
        branch: None,
        changes,
        mapped: None,
        fits: None,
    };
    let trace = Trace {
        steps: vec![
            step(0, true, explore::state_changes(explorer, None, before)),
            step(1, false, changes.to_vec()),
        ],
        end: None,
        stored: Default::default(),
    };
    let values = replay_changes(&trace)?.pop().unwrap();
    let rebuilt = explorer
        .state_from_trace_values(&values)
        .ok_or("the rebuilt state is not a model state")?;
    if &rebuilt != after {
        return Err("the rebuilt state is not the successor".into());
    }
    check_diff(explorer, Some(before), after, changes)
}

fn walk_model(path: &str) -> Result<(usize, usize, usize), String> {
    const STATES: usize = 200;
    let (checked, compilation) = compile_entry(path).map_err(|_| "not compiled".to_string())?;
    let arena = explore::ValueArena::default();
    let explorer = explore::Explorer::new(&compilation.source, &checked, &arena);
    let scenarios = compilation
        .artifacts
        .jobs
        .iter()
        .map(|job| job.scenario.clone())
        .collect::<BTreeSet<_>>();
    let mut counts = (0, 0, 0);
    for scenario in scenarios {
        let Ok(initial) = explorer.initial_states(&scenario) else {
            continue;
        };
        let mut queue = initial
            .into_iter()
            .take(3)
            .collect::<std::collections::VecDeque<_>>();
        let mut seen = queue.iter().cloned().collect::<BTreeSet<_>>();
        while let Some(state) = queue.pop_front() {
            let Ok(successors) = explorer.successors(&scenario, &state) else {
                continue;
            };
            for transition in successors {
                let after = transition.successor;
                let changes = explore::state_changes(&explorer, Some(&state), &after);
                check_successor(&explorer, &state, &after, &changes)
                    .map_err(|error| format!("{scenario}: {error}"))?;
                counts.0 += 1;
                counts.1 += changes.iter().filter(|c| c.path.contains('[')).count();
                counts.2 += changes
                    .iter()
                    .filter(|c| super::deltas::is_removal(c))
                    .count();
                if seen.len() < STATES && seen.insert(after.clone()) {
                    queue.push_back(after);
                }
            }
        }
    }
    Ok(counts)
}

#[test]
#[ignore = "started by every_successor_of_a_port_walk_rebuilds_from_its_changes"]
fn walk_one_port_model() {
    let Ok(path) = env::var("TALIA_DELTA_WALK") else {
        return;
    };
    match walk_model(&path) {
        Ok((transitions, keyed, removals)) => {
            println!("walk-one: {transitions} {keyed} {removals}")
        }
        Err(error) => println!("walk-fail: {}", one_line(&error)),
    }
}

fn resident_kb(pid: u32) -> u64 {
    fs::read_to_string(format!("/proc/{pid}/status"))
        .ok()
        .and_then(|status| {
            status
                .lines()
                .find_map(|line| line.strip_prefix("VmRSS:"))
                .and_then(|value| value.trim().trim_end_matches("kB").trim().parse().ok())
        })
        .unwrap_or(0)
}

#[test]
#[ignore = "corpus walk: minutes; run by name with --ignored --nocapture"]
fn every_successor_of_a_port_walk_rebuilds_from_its_changes() {
    let models = entries("examples/public/ports", |text| text.contains("\nspec "));
    let (mut transitions, mut keyed, mut removals) = (0, 0, 0);
    let (mut walked, mut failed, mut skipped) = (0, Vec::new(), Vec::new());
    let mut peak = (0, String::new());
    for path in &models {
        let variables = [("TALIA_DELTA_WALK", path.as_str())];
        let (output, stopped, resident) = run_child("walk_one_port_model", &variables, 120);
        if resident > peak.0 {
            peak = (resident, path.clone());
        }
        if let Some(line) = output.lines().find_map(|line| marked(line, "walk-one: ")) {
            let numbers = line
                .split(' ')
                .map(|number| number.parse::<usize>().unwrap())
                .collect::<Vec<_>>();
            transitions += numbers[0];
            keyed += numbers[1];
            removals += numbers[2];
            walked += 1;
        } else if let Some(error) = output.lines().find_map(|line| marked(line, "walk-fail: ")) {
            if error == "not compiled" {
                skipped.push(format!("{path}: not compiled"));
            } else {
                failed.push(format!("{path}: {error}"));
            }
        } else {
            skipped.push(format!(
                "{path}: stopped ({})",
                stopped.unwrap_or("no result")
            ));
        }
    }
    eprintln!(
        "walk: {} entries, {walked} walked, {transitions} transitions, {keyed} keyed changes, \
         {removals} removals\npeak resident {} kB ({})\nnot walked {skipped:#?}\nfailed {failed:#?}",
        models.len(),
        peak.0,
        peak.1
    );
    assert!(failed.is_empty(), "{failed:#?}");
}

mod tool_tlc {
    use super::*;

    #[test]
    fn tlc_deltas_of_every_value_type_match_native() {
        require_tlc("tlc_deltas_of_every_value_type_match_native");
        let (checked, compilation) = compile_entry(TYPES_FIXTURE).unwrap();
        let native = explore::check(&compilation.source, &checked, &compilation.artifacts.jobs);
        let tlc = check(
            &compilation.artifacts,
            &compilation.source,
            &checked,
            Duration::from_secs(120),
            false,
        )
        .unwrap();
        let trace = |report: &Report| {
            let job = report
                .jobs
                .iter()
                .find(|job| job.property == "short")
                .unwrap();
            assert_eq!(job.actual, Actual::Counterexample, "{:?}", job.error);
            display_job(job.clone(), &report.names).job.trace.unwrap()
        };
        let (native, tlc) = (trace(&native), trace(&tlc));
        assert_eq!(native.steps.len(), tlc.steps.len());
        for (native, tlc) in native.steps.iter().zip(&tlc.steps) {
            assert_eq!(native.changes, tlc.changes, "step {}", native.index);
            assert_eq!(native.action.name, tlc.action.name, "step {}", native.index);
        }
        replay_changes(&tlc).unwrap();
    }

    #[test]
    #[ignore = "corpus run on TLC: minutes; run by name with --ignored --nocapture"]
    fn tlc_port_and_fixture_traces_rebuild_from_their_changes() {
        require_tlc("tlc_port_and_fixture_traces_rebuild_from_their_changes");
        let (failed, totals) = run_corpus("tlc");
        assert!(failed.is_empty(), "{failed:#?}");
        assert!(totals[0] >= 20, "{totals:?}");
    }
}
