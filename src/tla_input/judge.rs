use super::judge_tlc::tlc;
use super::{Refusal, cfg, import_with, read_cfg};
use crate::clock::Instant;
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::atomic::{AtomicU64, Ordering},
    time::{Duration, SystemTime, UNIX_EPOCH},
};

pub struct Options {
    pub talia: PathBuf,
    pub workers: usize,
    pub timeout: Duration,
    pub tlc_heap_mb: usize,
    pub force_isolated: bool,
}

mod errors;
mod native;
mod verdict;

pub(super) use native::native_job;
use native::{SharedForm, all_of, native, shared_form, shared_job};
pub use verdict::{Judgement, Outcome, PINNED, RELEASED, Row};

#[cfg(test)]
mod error_tests;
#[cfg(test)]
mod regression_tests;
#[cfg(test)]
mod tests;

pub(super) static SERIAL: AtomicU64 = AtomicU64::new(0);

struct Folder(PathBuf);

impl Folder {
    fn new() -> Result<Self, String> {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|error| error.to_string())?
            .as_nanos();
        let serial = SERIAL.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "talia-judge-{}-{nanos}-{serial}",
            std::process::id()
        ));
        fs::create_dir(&path)
            .map_err(|error| format!("cannot create {}: {error}", path.display()))?;
        crate::observe::account::folder_made(&path);
        Ok(Self(path))
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let removed = fs::remove_dir_all(&self.0);
        crate::observe::account::folder_removed(&self.0, removed.is_ok());
    }
}

pub enum Failure {
    Refused(Refusal),
    Tool(String),
}

pub fn judge(tla: &Path, cfg_path: Option<&Path>, options: &Options) -> Result<Judgement, Failure> {
    let default_cfg = tla.with_extension("cfg");
    let cfg_path = cfg_path.unwrap_or(&default_cfg);
    let cfg = read_cfg(cfg_path).map_err(Failure::Refused)?;
    let quiet = import_with(tla, Some(cfg_path), true).map_err(Failure::Refused)?;
    let folder = Folder::new().map_err(Failure::Tool)?;
    let tool = |message: String| Failure::Tool(message);
    let quiet_path = folder.0.join("quiet").join(&quiet.file_name);
    fs::create_dir(folder.0.join("quiet")).map_err(|error| tool(error.to_string()))?;
    fs::write(&quiet_path, &quiet.text).map_err(|error| tool(error.to_string()))?;
    let judge = if quiet.pinned_judge { PINNED } else { RELEASED };
    let one_worker = quiet.tlc_one_worker;
    let tlc = |tla: &Path, text: &str, folder: &Path, options: &Options| {
        let single;
        let options = if one_worker {
            single = Options {
                talia: options.talia.clone(),
                workers: 1,
                timeout: options.timeout,
                tlc_heap_mb: options.tlc_heap_mb,
                force_isolated: options.force_isolated,
            };
            &single
        } else {
            options
        };
        tlc(tla, text, folder, options, judge)
    };
    let label = verdict::judge_label(judge);
    if label == verdict::TEST_RUNNER {
        eprintln!("warning: a test runner replaced the tools; this result is not judged");
    }
    let done = |rows| Judgement {
        rows,
        judge: label,
        warnings: quiet.warnings.clone(),
    };
    if quiet.constant {
        let quiet_report = native(&quiet_path, &["<structural>"], options).map_err(tool)?;
        let mut rows = Vec::new();
        if let Some(detail) = native::required_fault(&quiet_report, &[]) {
            record_fault(&mut rows, detail)?;
        }
        let text = cfg::write(&cfg, &[], &[], false);
        let tlc = tlc(tla, &text, &folder.0, options).map_err(tool)?;
        record(
            &mut rows,
            super::judge_assume::row(tlc, &quiet_report, &quiet),
        )?;
        return Ok(done(rows));
    }
    let quiet_report = native(&quiet_path, &[], options).map_err(tool)?;
    let form = shared_form(&quiet_report, &quiet.properties);
    let quiet_fault = native::required_fault(&quiet_report, &quiet.properties);
    let isolated =
        form != SharedForm::Timeout && (options.force_isolated || form == SharedForm::Isolate);
    let mut rows = Vec::new();
    if let Some(detail) = &quiet_fault {
        record_fault(&mut rows, detail.clone())?;
    }
    let mut grouped: Vec<(&String, Vec<&String>)> = Vec::new();
    for (tla_name, talia_name) in &quiet.properties {
        match grouped.iter_mut().find(|(known, _)| *known == tla_name) {
            Some((_, parts)) => parts.push(talia_name),
            None => grouped.push((tla_name, vec![talia_name])),
        }
    }
    for (tla_name, talia_names) in grouped {
        let invariant = cfg.invariants.iter().any(|(name, _)| name == tla_name);
        let (invariants, properties): (Vec<&str>, Vec<&str>) = if invariant {
            (vec![tla_name.as_str()], vec![])
        } else {
            (vec![], vec![tla_name.as_str()])
        };
        let text = cfg::write(&cfg, &invariants, &properties, false);
        let names: Vec<&str> = talia_names.iter().map(|name| name.as_str()).collect();
        let selected_report = if isolated {
            let report = native(&quiet_path, &names, options).map_err(tool)?;
            if let Some(detail) = native::selected_fault(&report, &names) {
                record_fault(&mut rows, detail)?;
            }
            Some(report)
        } else {
            None
        };
        let report = selected_report.as_ref().unwrap_or(&quiet_report);
        let tlc = tlc(tla, &text, &folder.0, options).map_err(tool)?;
        record_types(&mut rows, &quiet_report, &tlc)?;
        record_types(&mut rows, report, &tlc)?;
        record(
            &mut rows,
            Row {
                job: tla_name.clone(),
                tlc,
                native: all_of(
                    talia_names
                        .iter()
                        .map(|name| {
                            if let Some(detail) = &quiet_fault {
                                Outcome {
                                    verdict: "error".into(),
                                    states: None,
                                    detail: detail.clone(),
                                }
                            } else {
                                shared_job(report, name, !isolated && form == SharedForm::Timeout)
                            }
                        })
                        .collect(),
                ),
            },
        )?;
    }
    if quiet.properties.is_empty() && !cfg.check_deadlock {
        let selected_report = if isolated {
            let report = native(&quiet_path, &["<structural>"], options).map_err(tool)?;
            if let Some(detail) = native::selected_fault(&report, &["<structural>"]) {
                record_fault(&mut rows, detail)?;
            }
            Some(report)
        } else {
            None
        };
        let report = selected_report.as_ref().unwrap_or(&quiet_report);
        let tlc = tlc(tla, &cfg::write(&cfg, &[], &[], false), &folder.0, options).map_err(tool)?;
        record_types(&mut rows, &quiet_report, &tlc)?;
        record_types(&mut rows, report, &tlc)?;
        record(
            &mut rows,
            Row {
                job: "states".into(),
                tlc,
                native: shared_job(
                    report,
                    "<structural>",
                    !isolated && form == SharedForm::Timeout,
                ),
            },
        )?;
    }
    if quiet.properties.is_empty()
        && cfg.check_deadlock
        && native::structural_failure(&quiet_report)
    {
        let tlc = tlc(tla, &cfg::write(&cfg, &[], &[], false), &folder.0, options).map_err(tool)?;
        record_types(&mut rows, &quiet_report, &tlc)?;
    }
    if cfg.check_deadlock {
        let full = import_with(tla, Some(cfg_path), false).map_err(Failure::Refused)?;
        let full_path = folder.0.join("full").join(&full.file_name);
        fs::create_dir(folder.0.join("full")).map_err(|error| tool(error.to_string()))?;
        fs::write(&full_path, &full.text).map_err(|error| tool(error.to_string()))?;
        let report = native(&full_path, &["<structural>"], options).map_err(tool)?;
        if let Some(detail) = native::selected_fault(&report, &["<structural>"]) {
            record_fault(&mut rows, detail)?;
        }
        let tlc = tlc(tla, &cfg::write(&cfg, &[], &[], true), &folder.0, options).map_err(tool)?;
        record(
            &mut rows,
            Row {
                job: "deadlock".into(),
                tlc,
                native: native_job(&report, "<structural>"),
            },
        )?;
    }
    Ok(done(rows))
}

pub fn tlc_alone(
    tla: &Path,
    cfg_text: &str,
    options: &Options,
    launcher: Option<&Path>,
) -> Result<Outcome, String> {
    let folder = Folder::new()?;
    super::judge_tlc::tlc_with(tla, cfg_text, &folder.0, options, RELEASED, launcher)
}

fn record_fault(rows: &mut Vec<Row>, detail: String) -> Result<(), Failure> {
    if rows
        .iter()
        .any(|row| row.job == "native fault" && row.native.detail == detail)
    {
        return Ok(());
    }
    record(
        rows,
        Row {
            job: "native fault".into(),
            tlc: Outcome {
                verdict: "unavailable".into(),
                states: None,
                detail: "native failed before the property comparisons".into(),
            },
            native: Outcome {
                verdict: "error".into(),
                states: None,
                detail,
            },
        },
    )
}

fn record_types(rows: &mut Vec<Row>, report: &Value, tlc: &Outcome) -> Result<(), Failure> {
    if native::structural_failure(report) && !rows.iter().any(|row| row.job == "<types>") {
        record(
            rows,
            Row {
                job: "<types>".into(),
                tlc: tlc.clone(),
                native: Outcome {
                    verdict: "violated".into(),
                    states: None,
                    detail: native_job(report, "<structural>").detail,
                },
            },
        )?;
    }
    Ok(())
}

fn record(rows: &mut Vec<Row>, row: Row) -> Result<(), Failure> {
    if let Some(path) = std::env::var_os("TALIA_TLA_JUDGE_ROWS") {
        use std::io::Write;
        let mut file = fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .map_err(|error| Failure::Tool(format!("cannot open judge rows: {error}")))?;
        writeln!(file, "{}", row.json())
            .map_err(|error| Failure::Tool(format!("cannot append judge row: {error}")))?;
    }
    rows.push(row);
    Ok(())
}

pub(super) fn run(
    command: &mut Command,
    tool: &str,
    timeout: Duration,
) -> Result<(Option<i32>, String, String), String> {
    let out_path;
    let err_path;
    {
        let serial = SERIAL.fetch_add(1, Ordering::Relaxed);
        out_path =
            std::env::temp_dir().join(format!("talia-judge-out-{}-{serial}", std::process::id()));
        err_path = out_path.with_extension("err");
    }
    let stdout = fs::File::create(&out_path).map_err(|error| error.to_string())?;
    let stderr = fs::File::create(&err_path).map_err(|error| error.to_string())?;
    let runner = crate::test_hook!(os "JUDGE_RUNNER");
    let mut wrapped;
    let command = if let Some(path) = &runner {
        wrapped = Command::new(path);
        wrapped
            .arg(tool)
            .arg(command.get_program())
            .args(command.get_args());
        if let Some(directory) = command.get_current_dir() {
            wrapped.current_dir(directory);
        }
        for (key, value) in command.get_envs() {
            if let Some(value) = value {
                wrapped.env(key, value);
            } else {
                wrapped.env_remove(key);
            }
        }
        &mut wrapped
    } else {
        command
    };
    let mut child = command
        .stdin(Stdio::null())
        .stdout(stdout)
        .stderr(stderr)
        .spawn()
        .map_err(|error| format!("cannot start {tool}: {error}"))?;
    let token =
        crate::observe::account::child_started_at(tool, child.id(), false, command.get_program());
    let deadline = Instant::now() + timeout;
    let status = loop {
        match child.try_wait().map_err(|error| error.to_string())? {
            Some(status) => break Some(status),
            None if Instant::now() >= deadline => {
                let _ = child.kill();
                let _ = child.wait();
                break None;
            }
            None => std::thread::sleep(Duration::from_millis(20)),
        }
    };
    crate::observe::account::child_ended(
        token,
        if status.is_some() { "exit" } else { "timeout" },
        status.as_ref(),
    );
    let output = fs::read_to_string(&out_path)
        .map_err(|error| format!("cannot read {tool} output: {error}"));
    let errors = fs::read_to_string(&err_path)
        .map_err(|error| format!("cannot read {tool} errors: {error}"));
    let _ = fs::remove_file(&out_path);
    let _ = fs::remove_file(&err_path);
    Ok((
        status.and_then(|status| {
            let code = status.code().unwrap_or(-1);
            (runner.is_none() || code != 124).then_some(code)
        }),
        output?,
        errors?,
    ))
}
