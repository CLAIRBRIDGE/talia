use super::*;
use serde_json::Value;
use talia::tla_input::Import;

mod module;
mod states;
mod tla_text;
mod tool_tlc {
    use super::*;
    mod constraints;
    mod mutants;
}

use module::{End, Replay};

#[derive(Debug)]
pub(super) enum Answer {
    Accepted,
    Out(String),
    Rejected(String),
}

const KNOWN: &[(&str, &str, &str, &str)] = &[];

const PROPERTY: &str = "a PROPERTY row: the check replays INVARIANT and deadlock traces";
const PINNED: &str = "the import needs the pinned 1.8 build of TLC (a second module in a file)";
const CONSTANT: &str = "a model with no VARIABLE: no trace";
const ASSUME: &str = "an ASSUME row: a false ASSUME has no trace";
const OTHER: &str = "a row that is no cfg INVARIANT, PROPERTY, ASSUME or deadlock";

pub(super) fn outcomes(tla: &Path, cfg: &Path, report: &Value) -> Vec<(String, Answer)> {
    let rows: Vec<(String, String)> = report["rows"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|row| row["equal"] == true)
        .filter_map(|row| {
            let verdict = row["native"]["verdict"].as_str()?;
            let job = row["job"].as_str()?;
            matches!(verdict, "violated" | "deadlock")
                .then(|| (job.to_string(), verdict.to_string()))
        })
        .collect();
    if rows.is_empty() {
        return Vec::new();
    }
    let all = |answer: &str| -> Vec<(String, Answer)> {
        rows.iter()
            .map(|(job, _)| (job.clone(), Answer::Out(answer.into())))
            .collect()
    };
    if report["judge"] == talia::tla_input::judge::PINNED {
        return all(PINNED);
    }
    let parsed = match talia::tla_input::read_cfg(cfg) {
        Ok(parsed) => parsed,
        Err(refusal) => return all(&format!("REJECTED: the cfg does not read: {refusal}")),
    };
    let mut answers = Vec::new();
    for (job, verdict) in rows {
        let invariant = parsed.invariants.iter().any(|(name, _)| *name == job);
        let answer = if job == "deadlock" && verdict == "deadlock" {
            traces(tla, cfg, &parsed, None)
        } else if invariant && verdict == "violated" {
            traces(tla, cfg, &parsed, Some(&job))
        } else if parsed.properties.iter().any(|(name, _)| *name == job) {
            vec![Ok(Answer::Out(PROPERTY.into()))]
        } else if job == "assumptions" {
            vec![Ok(Answer::Out(ASSUME.into()))]
        } else {
            vec![Ok(Answer::Out(OTHER.into()))]
        };
        for answer in answer {
            let answer = match answer {
                Ok(answer) => answer,
                Err(replay) => match replay.run() {
                    Ok(outcome) if module::accepted(&outcome) => Answer::Accepted,
                    Ok(outcome) => Answer::Rejected(format!(
                        "TLC: {} with {:?} states: {}\n{}\n{}",
                        outcome.verdict,
                        outcome.states,
                        outcome.detail,
                        replay.module(),
                        replay.cfg_text()
                    )),
                    Err(error) => Answer::Rejected(format!("TLC did not run: {error}")),
                },
            };
            answers.push((job.clone(), answer));
        }
    }
    answers
}

fn traces(
    tla: &Path,
    cfg: &Path,
    parsed: &talia::tla_input::cfg::Cfg,
    job: Option<&str>,
) -> Vec<Result<Answer, Box<Replay>>> {
    let rejected = |text: String| vec![Ok(Answer::Rejected(text))];
    let import = match talia::tla_input::import_with(tla, Some(cfg), job.is_some()) {
        Ok(import) => import,
        Err(refusal) => return rejected(format!("the import failed: {refusal}")),
    };
    if import.constant {
        return vec![Ok(Answer::Out(CONSTANT.into()))];
    }
    let names: Vec<String> = match job {
        Some(job) => import
            .properties
            .iter()
            .filter(|(tla_name, _)| tla_name == job)
            .map(|(_, talia)| talia.clone())
            .collect(),
        None => vec!["<structural>".into()],
    };
    let wanted = if job.is_some() {
        "Counterexample"
    } else {
        "Deadlock"
    };
    let report = match native(&import, &names) {
        Ok(report) => report,
        Err(error) => return rejected(error),
    };
    let found: Vec<&Value> = report["jobs"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|entry| {
            names.iter().any(|name| entry["property"] == name.as_str())
                && entry["actual"] == wanted
                && entry["trace"].is_object()
        })
        .map(|entry| &entry["trace"])
        .collect();
    if found.is_empty() {
        return rejected(format!(
            "native gives no {wanted} trace for {names:?}: {report:#}"
        ));
    }
    let end = job.map_or(End::Deadlock, |job| End::Invariant(job.into()));
    found
        .into_iter()
        .map(|trace| replay_of(tla, parsed, &import, trace, end.clone()).map(Box::new))
        .map(|result| match result {
            Ok(replay) => Err(replay),
            Err(answer) => Ok(answer),
        })
        .collect()
}

fn native(import: &Import, names: &[String]) -> Result<Value, String> {
    static SERIAL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let serial = SERIAL.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let folder = new_folder(&format!("replay-{serial}"));
    std::fs::create_dir_all(&folder).map_err(|error| error.to_string())?;
    let path = folder.join(&import.file_name);
    std::fs::write(&path, &import.text).map_err(|error| error.to_string())?;
    let mut args = vec![
        "check".to_string(),
        path.display().to_string(),
        "--json".into(),
        "--workers".into(),
        "1".into(),
        "--timeout".into(),
        "120".into(),
    ];
    for name in names {
        args.extend(["--property".into(), name.clone()]);
    }
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let output = talia(&args);
    let _ = std::fs::remove_dir_all(&folder);
    serde_json::from_slice(&output.stdout).map_err(|error| {
        format!(
            "the native report is not JSON: {error}: {}",
            String::from_utf8_lossy(&output.stderr)
        )
    })
}

fn replay_of(
    tla: &Path,
    parsed: &talia::tla_input::cfg::Cfg,
    import: &Import,
    trace: &Value,
    end: End,
) -> Result<Replay, Answer> {
    if !trace["end"].is_null() {
        return Err(Answer::Out(format!(
            "a trace that ends in a loop or stuttering: {}",
            trace["end"]
        )));
    }
    let map = &import.trace_map;
    let (Some(init), Some(next)) = (map.init.clone(), map.next.clone()) else {
        return Err(Answer::Out(
            "the Init or the Next of the spec is not a definition name".into(),
        ));
    };
    let states = states::states(trace)
        .map_err(|error| Answer::Rejected(format!("the trace does not rebuild: {error}")))?;
    let mut texts = Vec::new();
    for state in &states {
        let mut values = Vec::new();
        for (talia, tla_name, shape) in &map.variables {
            let value = state.get(talia).ok_or_else(|| {
                Answer::Rejected(format!("the trace has no value of {talia} ({tla_name})"))
            })?;
            values.push(tla_text::text(value, shape, 1).map_err(|gap| match gap {
                tla_text::Gap::Unmapped(reason) => Answer::Out(reason),
                tla_text::Gap::Form(what) => {
                    Answer::Rejected(format!("{talia} ({tla_name}) is not {what}"))
                }
            })?);
        }
        texts.push(values);
    }
    Ok(Replay {
        tla: tla.to_path_buf(),
        cfg: parsed.clone(),
        declare: map.declare.clone(),
        init,
        next,
        variables: map
            .variables
            .iter()
            .map(|(_, name, _)| name.clone())
            .collect(),
        states: texts,
        end,
    })
}

pub(super) fn category(answer: &Answer) -> String {
    match answer {
        Answer::Accepted => "trace accepted by TLC".into(),
        Answer::Out(reason) => format!("out of coverage: {reason}"),
        Answer::Rejected(_) => "REJECTED by TLC".into(),
    }
}

fn safety_gap(answer: &Answer) -> bool {
    matches!(answer, Answer::Out(reason) if ![PROPERTY, PINNED, CONSTANT, ASSUME, OTHER].contains(&reason.as_str()))
}

pub(super) fn replay(tla: &Path, cfg: &Path, report: &Value) {
    let started = std::time::Instant::now();
    let answers = outcomes(tla, cfg, report);
    if answers.is_empty() {
        return;
    }
    let name = |path: &Path| path.file_name().unwrap().to_string_lossy().into_owned();
    let (spec, cfg_name) = (name(tla), name(cfg));
    let parent = tla.parent().map(name).unwrap_or_default();
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("target/certificate/tlc-replay");
    let _ = std::fs::create_dir_all(&folder);
    let mut lines: Vec<String> = answers
        .iter()
        .map(|(job, answer)| format!("{spec}\t{cfg_name}\t{job}\t{}\n", category(answer)))
        .collect();
    lines.push(format!("seconds\t{:.2}\n", started.elapsed().as_secs_f64()));
    let file = folder.join(format!("{parent}-{spec}-{cfg_name}.txt"));
    let _ = std::fs::write(file, lines.concat());
    let mut faults = Vec::new();
    for (job, answer) in &answers {
        let known = KNOWN
            .iter()
            .any(|entry| entry.0 == spec && entry.1 == cfg_name && entry.2 == job.as_str());
        match answer {
            Answer::Rejected(detail) => faults.push(format!("{spec} {cfg_name} {job}: {detail}")),
            answer if safety_gap(answer) && !known => faults.push(format!(
                "{spec} {cfg_name} {job}: {} (not in KNOWN)",
                category(answer)
            )),
            _ => {}
        }
    }
    assert!(
        faults.is_empty(),
        "check 3 of the certificate, the TLC replay of a counterexample:\n{}",
        faults.join("\n")
    );
}

const CORPUS_CEILING: usize = 0;

pub(super) fn corpus_row(
    path: &str,
    tla: &Path,
    cfg: &Path,
    report: Option<&Value>,
    table: &mut Vec<(String, String)>,
) -> Vec<String> {
    let answers = report.map_or_else(Vec::new, |report| outcomes(tla, cfg, report));
    let mut faults = Vec::new();
    for (job, answer) in answers {
        let kind = if safety_gap(&answer) {
            format!("safety trace {}", category(&answer))
        } else {
            category(&answer)
        };
        table.push((format!("{path} {job}"), kind));
        if let Answer::Rejected(detail) = answer {
            faults.push(format!(
                "{path} {job}: the TLC replay rejects the trace: {detail}"
            ));
        }
    }
    faults
}

pub(super) fn corpus_table(folder: &Path, table: &[(String, String)]) {
    let mut counts: std::collections::BTreeMap<&str, usize> = Default::default();
    for (_, kind) in table {
        *counts.entry(kind).or_default() += 1;
    }
    let mut text = String::from("TLC replay of each native safety counterexample\n\n");
    for (kind, count) in &counts {
        text.push_str(&format!("{count:4}  {kind}\n"));
    }
    text.push('\n');
    for (row, kind) in table {
        text.push_str(&format!("{row}: {kind}\n"));
    }
    std::fs::write(folder.join("replay.md"), &text).unwrap();
    eprintln!("{text}");
    let gaps = table
        .iter()
        .filter(|(_, kind)| kind.starts_with("safety trace out of coverage"))
        .count();
    assert!(
        gaps == CORPUS_CEILING,
        "corpus safety traces out of coverage: {gaps} > {CORPUS_CEILING}\n{text}"
    );
}
