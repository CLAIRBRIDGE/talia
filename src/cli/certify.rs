use super::*;
use serde::Serialize;
use talia::certification::results::{self, Checker};

pub(super) fn translation(args: &CheckArgs, model: &LoadedModel) -> Result<(), String> {
    if args.certify_translation {
        let packet = certification::packet(&model.authored, &model.checked)?;
        let certificate = certify_packet(model, &packet, vec![])?;
        eprintln!(
            "Certified scalar Next relation with {} before checking",
            certificate.lean_version
        );
    }
    Ok(())
}

pub(super) fn prepare(args: &CheckArgs) -> Result<Option<Checker>, String> {
    if !args.certify {
        return Ok(None);
    }
    if is_tla(&args.entry) && args.engine.name() == "parity" {
        return Err("--certify does not apply to a .tla entry with --engine parity: that run writes no talia report; use --engine native, tlc, apalache or symbolic".into());
    }
    results::open()
        .map(Some)
        .map_err(|error| format!("talia check --certify: {error}. {}", results::FIX))
}

#[path = "certify_lines.rs"]
mod lines;
use lines::*;

#[derive(Serialize)]
struct Entry {
    ordinal: usize,
    job: Vec<usize>,
    property: String,
    spec: String,
    scenario: String,
    actual: String,
    engine: String,
    result: &'static str,
    #[serde(skip_serializing_if = "Option::is_none")]
    class: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    reason: Option<String>,
}

#[derive(Serialize)]
struct Summary {
    checker: &'static str,
    format: String,
    lean: String,
    checker_sha256: String,
    checker_path: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    report_sha256: Option<String>,
    claim: &'static str,
    accepted: usize,
    rejected: usize,
    not_checked: usize,
    error: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    not_run: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    kept_report: Option<String>,
    traces: Vec<Entry>,
}

struct Folder {
    path: PathBuf,
    keep: bool,
}

impl Folder {
    fn create() -> Result<Self, String> {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_err(|error| error.to_string())?
            .as_nanos();
        let path = env::temp_dir().join(format!("talia-certify-{}-{nanos}", process::id()));
        let mut builder = fs::DirBuilder::new();
        #[cfg(unix)]
        std::os::unix::fs::DirBuilderExt::mode(&mut builder, 0o700);
        builder
            .create(&path)
            .map_err(|error| format!("cannot create {}: {error}", path.display()))?;
        talia::observe::account::folder_made(&path);
        Ok(Self { path, keep: false })
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        if self.keep {
            talia::observe::account::folder_kept(&self.path);
        } else {
            let removed = fs::remove_dir_all(&self.path);
            talia::observe::account::folder_removed(&self.path, removed.is_ok());
        }
    }
}

fn changed_files(files: &[(String, String)]) -> Vec<String> {
    files
        .iter()
        .filter(|(name, text)| fs::read_to_string(name).is_ok_and(|now| now != *text))
        .map(|(name, _)| name.clone())
        .collect()
}

pub(super) fn print_report(
    args: &CheckArgs,
    checker: Option<&Checker>,
    report: &mut trace::Report,
    finished: &graph_args::Finished,
    files: &[(String, String)],
) -> Result<(bool, String), String> {
    let json = with_tla_names(finished.json(report.json()));
    let Some(checker) = checker else {
        if args.json {
            print!("{}", memory_report::with_default_memory(json.clone()));
        } else {
            print!("{}", report.human_colored(report_color(args.color)));
        }
        return Ok((true, json));
    };
    let claims = claims_of(&json)?;
    let interrupted = report.was_interrupted() || trace::interrupted_by_signal();
    let mut summary = Summary {
        checker: results::CHECKER,
        format: format!("{} {}", results::FORMAT, results::FORMAT_VERSION),
        lean: checker.lean.clone(),
        checker_sha256: checker.sha256.clone(),
        checker_path: checker.path.display().to_string(),
        report_sha256: None,
        claim: "states",
        accepted: 0,
        rejected: 0,
        not_checked: 0,
        error: 0,
        not_run: None,
        kept_report: None,
        traces: vec![],
    };
    let mut folder = None;
    let answers: Vec<Answer> = if interrupted {
        summary.not_run = Some("the run was interrupted".into());
        claims
            .iter()
            .map(|_| Answer::NotChecked(None, "the run was interrupted before the check".into()))
            .collect()
    } else if claims.is_empty() {
        vec![]
    } else {
        let written = Folder::create().and_then(|made| {
            let file = made.path.join("report.json");
            fs::write(&file, &json)
                .map_err(|error| format!("cannot write {}: {error}", file.display()))?;
            Ok((made, file))
        });
        match written {
            Err(why) => claims
                .iter()
                .map(|_| {
                    Answer::Error(format!(
                        "talia cannot write the report file for the checker: {why}"
                    ))
                })
                .collect(),
            Ok((made, file)) => {
                let ran = results::run(
                    &checker.path,
                    &["--trace".as_ref(), args.entry.as_os_str(), file.as_os_str()],
                    Duration::from_secs(args.timeout),
                );
                let outcome = ran.and_then(|ran| {
                    if ran.interrupted {
                        summary.not_run = Some("the run was interrupted".into());
                        return Ok(claims
                            .iter()
                            .map(|_| {
                                Answer::NotChecked(None, "the run was interrupted during the check".into())
                            })
                            .collect());
                    }
                    let hash = match fs::read(&file) {
                        Ok(bytes) if bytes == json.as_bytes() => certification::checksum(&bytes),
                        _ => {
                            return Err("the report file that talia wrote for the checker changed before the check ended; the answer of the checker is not used".into());
                        }
                    };
                    let got = answers(&ran, &claims, args.timeout)?;
                    summary.report_sha256 = Some(hash);
                    Ok(got)
                });
                folder = Some((made, file));
                outcome.unwrap_or_else(|why| {
                    let why = match why.strip_prefix(UNBOUND) {
                        Some(rest) => {
                            let changed = changed_files(files);
                            if changed.is_empty() {
                                rest.to_string()
                            } else {
                                format!("{rest}; changed during the run: {}", changed.join(", "))
                            }
                        }
                        None => why,
                    };
                    claims.iter().map(|_| Answer::Error(why.clone())).collect()
                })
            }
        }
    };
    for (claim, answer) in claims.iter().zip(&answers) {
        let (result, class, reason) = match answer {
            Answer::Accepted => ("accepted", None, None),
            Answer::Rejected(why) => ("rejected", None, Some(why.clone())),
            Answer::NotChecked(class, why) => ("not_checked", class.clone(), Some(why.clone())),
            Answer::Error(why) => ("error", None, Some(why.clone())),
        };
        match result {
            "accepted" => summary.accepted += 1,
            "rejected" => summary.rejected += 1,
            "not_checked" => summary.not_checked += 1,
            _ => summary.error += 1,
        }
        summary.traces.push(Entry {
            ordinal: claim.ordinal,
            job: claim.path.clone(),
            property: claim.property.clone(),
            spec: claim.spec.clone(),
            scenario: claim.scenario.clone(),
            actual: claim.actual.clone(),
            engine: claim.engine.clone(),
            result,
            class,
            reason,
        });
    }
    let mut printed = json;
    if summary.rejected > 0
        && let Some((made, file)) = folder.as_mut()
    {
        made.keep = true;
        summary.kept_report = Some(file.display().to_string());
        for (claim, answer) in claims.iter().zip(&answers) {
            if let Answer::Rejected(why) = answer {
                reject(report, claim, why, file);
            }
        }
        printed = with_tla_names(finished.json(report.json()));
    }
    drop(folder);
    if args.json {
        print!(
            "{}",
            memory_report::with_default_memory(talia::source_record::with_field(
                printed.clone(),
                "certificate",
                &summary
            ))
        );
    } else {
        print!("{}", report.human_colored(report_color(args.color)));
        print!("{}", text(&summary));
    }
    Ok((summary.rejected == 0 && summary.error == 0, printed))
}

fn reject(report: &mut trace::Report, claim: &Claim, why: &str, file: &Path) {
    let mut jobs = &mut report.jobs;
    let (last, outer) = claim.path.split_last().expect("a job path");
    for at in outer {
        jobs = &mut jobs[*at].index_results;
    }
    let job = &mut jobs[*last];
    job.error = Some(format!(
        "Talia fault: the Lean check rejects the trace of this {} from engine {}: {why}. The report that the check read is kept at {}. Talia does not give this result. Please report this fault of Talia, with the model and that file, then remove the folder {}.",
        claim.actual,
        claim.engine,
        file.display(),
        file.parent().unwrap_or(file).display()
    ));
    job.actual = trace::Actual::ToolError;
    job.matched = false;
    job.reason = None;
}

fn text(summary: &Summary) -> String {
    let mut out = format!(
        "\nLean certificate (talia-ref, Lean {}, {}): {} accepted, {} rejected, {} not checked, {} errors\n",
        summary.lean,
        summary.format,
        summary.accepted,
        summary.rejected,
        summary.not_checked,
        summary.error
    );
    out.push_str(&format!(
        "  checker {} (sha256 {})\n",
        summary.checker_path, summary.checker_sha256
    ));
    if let Some(why) = &summary.not_run {
        out.push_str(&format!("  not checked: {why}\n"));
    } else if summary.traces.is_empty() {
        out.push_str("  no counterexample trace to check\n");
    }
    for entry in &summary.traces {
        let mut whose = format!("{}, {}", entry.actual, entry.engine);
        if !entry.spec.is_empty() {
            whose.push_str(&format!(", spec {}", entry.spec));
        }
        if !entry.scenario.is_empty() {
            whose.push_str(&format!(", scenario {}", entry.scenario));
        }
        let answer = match (entry.result, &entry.class, &entry.reason) {
            ("not_checked", Some(class), Some(why)) => format!("not checked ({class}): {why}"),
            ("not_checked", None, Some(why)) => format!("not checked: {why}"),
            (result, _, Some(why)) => format!("{result}: {why}"),
            (result, _, None) => result.to_string(),
        };
        out.push_str(&format!(
            "  {} {} ({whose}): {answer}\n",
            entry.ordinal, entry.property
        ));
    }
    if let Some(file) = &summary.kept_report {
        let folder = Path::new(file).parent().map(Path::display);
        out.push_str(&format!(
            "  the report that the checker read is kept at {file}; remove the folder {} after the report of the fault\n",
            folder.map(|f| f.to_string()).unwrap_or_default()
        ));
    }
    if let Some(hash) = &summary.report_sha256 {
        out.push_str(&format!(
            "  The checker read the report file that talia wrote (sha256 {hash}) and the model files on disk; \"accepted\" means that its code checked each step of that file's trace and its end (tested, not proved); the proved theorem behind it says that the property can be broken in the reference model. talia-ref is the trusted part: compare its hash with your own build. To take talia out of the chain, run talia-ref --trace on the --json output.\n"
        ));
    }
    out
}

pub(super) fn memory_stop(json: bool, report: String) -> String {
    const WHY: &str = "the memory limit stopped the run";
    if json {
        talia::source_record::with_field(
            report,
            "certificate",
            &serde_json::json!({ "not_run": WHY }),
        )
    } else {
        format!("{report}\nLean certificate: not checked: {WHY}\n")
    }
}

#[cfg(test)]
#[path = "certify_tests.rs"]
mod tests;
