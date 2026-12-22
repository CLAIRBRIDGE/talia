use super::*;

mod corrupt;
mod engines;
mod layout;
mod parts;
mod proofs;
mod reader;
mod reader_fits;
pub(in crate::certificate::reference) mod wide;

const FOUR_WORKERS: &str = " (4 workers)";

const WIDE_FOLDER: &str = "tests/fixtures/live_cov/";

const FOLDERS: [&str; 3] = ["tests", "examples", "skills/talia/models"];

const FLOOR_MODELS: usize = 151;
const FLOOR_JOBS: usize = 376;
const FLOOR_TRACES: usize = 104;
const FLOOR_JOBS_AT_FOUR: usize = 413;
const CEILING_TRACE_KIND: usize = 56;
const BASELINE_TRACE_KINDS: &str = include_str!("trace-kind-baseline.tsv");
const ORDERS_LASSO: &str = concat!(
    "skills/talia/models/orders-run.tal\tpaid_orders_leave_paid\t",
    "Counterexample\tnative\tmain\ttwo_orders\tlasso"
);
const REFUSED_JOB_TRACES: &str = include_str!("trace-refused-jobs.tsv");

const KNOWN: [(&str, &str, &str); 7] = [
    (
        "tests/self/result_logic/repros/assert_deeper.tal",
        "not_eleven",
        "the expect is the result of TLC; the native engine and the reference give Counterexample \
         (tests/self/result_logic/NOTES.md, finding 5)",
    ),
    (
        "tests/self/result_logic/repros/step_invariant_deeper.tal",
        "no_jump",
        "the expect is the result of TLC; the native engine and the reference give Counterexample \
         (tests/self/result_logic/NOTES.md, finding 5)",
    ),
    (
        "tests/self/result_logic/repros/invariant_deeper.tal",
        "not_end",
        "the expect is the result of TLC; the native engine and the reference give Counterexample \
         (tests/self/result_logic/NOTES.md)",
    ),
    (
        "tests/self/result_logic/repros/order_deadlock_first.tal",
        "not_three",
        "the expect is the result of TLC, whose search order reports the deadlock first; native \
         decision B and the reference give Counterexample (tests/self/result_logic/NOTES.md)",
    ),
    (
        "tests/self/result_logic/repros/order_failure_first.tal",
        "not_three",
        "the expect is the result of TLC; the native engine and the reference give Counterexample \
         (tests/self/result_logic/NOTES.md)",
    ),
    (
        "tests/compiler/fixtures/valid/expectation-precedence.tal",
        "finishes",
        "a compiler fixture of which expect clause wins (tests/it/check/specs.rs), not a checked \
         result: with no fair clause the count can stay 0, so talia and the reference give \
         Counterexample",
    ),
    (
        "tests/self/result_logic/repros/allow_and_expect_deadlock.tal",
        "bounded",
        "a repro of an expect that can never pass: allow Deadlock turns the deadlock check off, so \
         talia and the reference give Holds (tests/self/result_logic/NOTES.md)",
    ),
];

const KNOWN_REFUSED: [&str; 8] = [
    "tests/compiler/fixtures/invalid/duplicate-expectation-target.tal",
    "tests/compiler/fixtures/invalid/unknown-expectation-target.tal",
    "tests/compiler/fixtures/invalid/wrong-outcome.tal",
    "tests/self/result_logic/repros/refinement/concrete_expect.tal",
    "tests/compiler/fixtures/invalid/spec-expect-unknown-clause.tal",
    "tests/compiler/fixtures/invalid/spec-expectation-conflict.tal",
    "tests/compiler/fixtures/invalid/spec-expectation-unknown.tal",
    "tests/compiler/fixtures/invalid/spec-expectation-wrong-outcome.tal",
];

const KNOWN_ALL_REFUSED: [&str; 4] = [
    "tests/tlc-regression/general/etest1/model.tal",
    "tests/tlc-regression/general/etest2/model.tal",
    "tests/tlc-regression/test-model/suite__etest1/model.tal",
    "tests/tlc-regression/test-model/suite__etest2/model.tal",
];

const ALL_REFUSED: &str = "model that talia refuses for a call with a wrong argument count, \
                           whose properties the reference refuses";

fn expected_by_spec(text: &str) -> BTreeMap<(String, String), String> {
    let mut out = BTreeMap::new();
    let mut spec = String::new();
    for line in text.lines() {
        let code = line.split('#').next().unwrap_or("");
        let words: Vec<&str> = code
            .split(|c: char| c.is_whitespace() || c == '{' || c == '}' || c == ',')
            .filter(|word| !word.is_empty())
            .collect();
        if words.first() == Some(&"spec")
            && let Some(name) = words.get(1)
        {
            spec = name.to_string();
        }
        for (name, verdict) in expected_names(code) {
            out.insert((spec.clone(), name), verdict);
        }
    }
    out
}

fn difference(name: &str, job: &str, category: &str) -> String {
    match KNOWN
        .iter()
        .find(|(model, property, _)| *model == name && *property == job)
    {
        Some((_, _, why)) => format!("known difference: {why}"),
        None => category.to_string(),
    }
}

type Events = Vec<(String, String)>;

fn event(out: &mut Events, category: impl Into<String>, detail: impl Into<String>) {
    out.push((category.into(), detail.into()));
}

fn trace_kind(job: &Value) -> String {
    let actual = job["actual"].as_str().unwrap_or("?");
    if actual == "Deadlock" {
        return "deadlock".into();
    }
    if actual == "Witness" {
        return "reach witness".into();
    }
    match (job["kind"].as_str(), job["step"].as_bool()) {
        (Some("assert"), _) => "assert".into(),
        (_, Some(true)) => "step invariant".into(),
        _ => "invariant".into(),
    }
}

fn one_model(bin: &Path, folder: &Path, at: usize, model: &Path) -> Events {
    let mut out = Events::new();
    let name = model.display().to_string();
    let reference = run_reference(bin, model);
    if let Some(failed) = &reference.failed {
        event(
            &mut out,
            "MODEL the reference gives no result",
            format!("{name}: {failed}"),
        );
        return out;
    }
    if let Some(reason) = &reference.all {
        event(
            &mut out,
            format!("model out of coverage: {}", reason_of(reason)),
            name,
        );
        return out;
    }
    let report = match talia_report(model) {
        Ok(report) => report,
        Err(why) => {
            let properties: Vec<&(String, Vec<String>)> = reference
                .jobs
                .iter()
                .filter(|(job, _)| job.as_str() != "<structural>")
                .map(|(_, verdict)| verdict)
                .collect();
            let all_refused = !properties.is_empty()
                && properties
                    .iter()
                    .all(|(verdict, _)| verdict.starts_with("refused("));
            let category = if KNOWN_REFUSED.contains(&name.as_str()) {
                "model that talia refuses for an invalid expect clause, which the reference does not read"
            } else if all_refused && KNOWN_ALL_REFUSED.contains(&name.as_str()) {
                ALL_REFUSED
            } else {
                "MODEL where talia gives no report and the reference decides"
            };
            event(&mut out, category, format!("{name}: {why}"));
            return out;
        }
    };
    event(&mut out, "model read by the reference", name.clone());
    let text = std::fs::read_to_string(model).unwrap_or_default();
    let expects = Expects {
        plain: expected_names(&text),
        by_spec: expected_by_spec(&text),
    };
    compare_jobs(&name, &reference, &report, &expects, &mut out);
    match talia_report_with(model, &["--engine", "native", "--workers", "4"]) {
        Ok(wide) => {
            let mut at_four = Events::new();
            compare_jobs(&name, &reference, &wide, &expects, &mut at_four);
            for (category, detail) in at_four {
                event(&mut out, format!("{category}{FOUR_WORKERS}"), detail);
            }
        }
        Err(why) => event(
            &mut out,
            "MODEL where talia gives no report at 4 workers and the reference decides",
            format!("{name}: {why}"),
        ),
    }
    let traced = report["jobs"].as_array().into_iter().flatten().any(|job| {
        !job["trace"].is_null()
            && matches!(
                job["actual"].as_str(),
                Some("Counterexample" | "Witness" | "Deadlock")
            )
    });
    if traced {
        let path = folder.join(format!("report-{at}.json"));
        std::fs::write(&path, report.to_string()).unwrap();
        check_model_traces(bin, model, &path, &name, &report, &reference, &mut out);
    }
    out
}

struct Expects {
    plain: BTreeMap<String, String>,
    by_spec: BTreeMap<(String, String), String>,
}

fn compare_jobs(
    name: &str,
    reference: &RefRun,
    report: &Value,
    expects: &Expects,
    out: &mut Events,
) {
    for job in report["jobs"].as_array().into_iter().flatten() {
        let property = job["property"].as_str().unwrap_or("?");
        let actual = job["actual"].as_str().unwrap_or("?");
        let (shown, index) = strip_index(property);
        let spec = job["spec"].as_str().unwrap_or("?").to_string();
        let scenario = job["scenario"].as_str().unwrap_or("?").to_string();
        let detail = if reference.pairs.is_empty() {
            format!("{name}: {property}")
        } else {
            format!("{name}: {property} ({spec}, {scenario})")
        };
        let jobs = if reference.pairs.is_empty() {
            &reference.jobs
        } else {
            match reference.pairs.get(&(spec.clone(), scenario.clone())) {
                Some(jobs) => jobs,
                None => {
                    event(
                        out,
                        "DISAGREE talia has a pair (spec, scenario) that the reference does not have",
                        detail,
                    );
                    continue;
                }
            }
        };
        let expected = if reference.pairs.is_empty() {
            expects.plain.get(&shown)
        } else {
            expects.by_spec.get(&(spec.clone(), shown.clone()))
        };
        let Some((verdict, indexes)) = jobs.get(&shown) else {
            event(
                out,
                "DISAGREE talia has a job that the reference does not have",
                detail,
            );
            continue;
        };
        if verdict.starts_with("refused(") {
            event(
                out,
                format!("job out of coverage: {}", reason_of(verdict)),
                detail,
            );
            continue;
        }
        if !matches!(
            actual,
            "Holds" | "Counterexample" | "Witness" | "Unreachable" | "Deadlock"
        ) {
            event(
                out,
                format!("job where talia gives no verdict ({actual})"),
                detail,
            );
            continue;
        }
        if actual != verdict {
            let category = "DISAGREE talia and the reference";
            event(
                out,
                category,
                format!("{detail}: talia {actual}, the reference {verdict}"),
            );
            continue;
        }
        let fails = matches!(actual, "Counterexample" | "Unreachable");
        if index.is_some() && fails && !indexes.iter().any(|shown| shown == property) {
            event(
                out,
                "DISAGREE talia names an index that does not fail in the reference",
                format!("{detail}: the reference {indexes:?}"),
            );
            continue;
        }
        match expected {
            Some(expected) if expected != verdict => {
                let category = difference(
                    name,
                    &shown,
                    "DISAGREE the expect of the model and the reference",
                );
                event(
                    out,
                    category,
                    format!("{detail}: expect {expected}, the reference and talia {verdict}"),
                );
            }
            Some(_) => event(out, "job equal (talia, the reference, the expect)", detail),
            None => event(
                out,
                "job equal (talia, the reference; no expect names it)",
                detail,
            ),
        }
    }
}

static TRACE_RUNS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static TRACE_MICROS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn check_model_traces(
    bin: &Path,
    model: &Path,
    report_path: &Path,
    name: &str,
    report: &Value,
    reference: &RefRun,
    out: &mut Events,
) {
    let began = std::time::Instant::now();
    let checked = check_traces(bin, model, report_path);
    TRACE_MICROS.fetch_add(
        u64::try_from(began.elapsed().as_micros()).unwrap_or(u64::MAX),
        std::sync::atomic::Ordering::Relaxed,
    );
    TRACE_RUNS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let lines = match checked {
        Ok(lines) => lines,
        Err(why) => {
            event(
                out,
                "TRACE the Lean check gives no result",
                format!("{name}: {why}"),
            );
            return;
        }
    };
    fn walk<'a>(
        jobs: &'a [Value],
        pair: Option<(String, String)>,
        out: &mut Vec<(&'a Value, (String, String))>,
    ) {
        for job in jobs {
            let own = match (job["spec"].as_str(), job["scenario"].as_str()) {
                (Some(spec), Some(scenario)) => (spec.to_string(), scenario.to_string()),
                _ => pair.clone().unwrap_or_default(),
            };
            out.push((job, own.clone()));
            if let Some(inner) = job["index_results"].as_array() {
                walk(inner, Some(own), out);
            }
        }
    }
    let mut jobs = Vec::new();
    walk(
        report["jobs"].as_array().map_or(&[][..], |v| v.as_slice()),
        None,
        &mut jobs,
    );
    for line in lines {
        let found = jobs
            .get(line.ordinal)
            .filter(|(job, _)| job["property"].as_str() == Some(&line.job));
        let kind = found.map_or("?".into(), |(job, _)| trace_kind(job));
        let pair = found.map(|(_, pair)| pair.clone());
        let detail = match &pair {
            Some((spec, scenario)) if !reference.pairs.is_empty() => {
                format!("{name}: {} ({}; {spec}, {scenario})", line.job, line.actual)
            }
            _ => format!("{name}: {} ({})", line.job, line.actual),
        };
        if line.answer == "accepted" {
            event(out, format!("trace accepted: {kind}"), detail);
        } else if line.answer.starts_with("rejected(") {
            event(
                out,
                "TRACE REJECTED by the Lean check",
                format!("{detail}: {}", line.answer),
            );
        } else {
            let category =
                coverage_reason_in(&line.job, line.class.as_deref(), reference, pair.as_ref());
            let refused_job = category.starts_with(TRACE_REFUSED_JOB);
            if category == TRACE_KIND || refused_job {
                let Some((job, (spec, scenario))) = found else {
                    event(out, "TRACE has no matching native report job", detail);
                    continue;
                };
                if job["actual"] != line.actual
                    || job["engine"] != line.engine
                    || job["trace"].is_null()
                {
                    event(out, "TRACE does not match the native report job", detail);
                    continue;
                }
                let coverage = if refused_job {
                    line.answer.as_str()
                } else {
                    line.class.as_deref().unwrap()
                };
                event(
                    out,
                    category,
                    format!(
                        "{name}\t{}\t{}\t{}\t{spec}\t{scenario}\t{coverage}",
                        line.job, line.actual, line.engine
                    ),
                );
            } else {
                event(out, category, format!("{detail}: {}", line.answer));
            }
        }
    }
}

pub(super) fn coverage_reason(job: &str, class: Option<&str>, reference: &RefRun) -> String {
    coverage_reason_in(job, class, reference, None)
}

fn coverage_reason_in(
    job: &str,
    class: Option<&str>,
    reference: &RefRun,
    pair: Option<&(String, String)>,
) -> String {
    match class {
        Some("lasso" | "temporal" | "types-ranges") => TRACE_KIND.into(),
        Some("job" | "evaluation" | "depth") => {
            let (shown, _) = strip_index(job);
            let jobs = if reference.pairs.is_empty() {
                Some(&reference.jobs)
            } else {
                pair.and_then(|pair| reference.pairs.get(pair))
            };
            match jobs.and_then(|jobs| jobs.get(&shown)) {
                Some((verdict, _)) if verdict.starts_with("refused(") => {
                    format!("{TRACE_REFUSED_JOB}: {}", reason_of(verdict))
                }
                _ => "TRACE NOT CHECKED on a model that the reference reads".into(),
            }
        }
        _ => "TRACE NOT CHECKED on a model that the reference reads".into(),
    }
}

pub(crate) const CLASSES: [&str; 9] = [
    "model",
    "job",
    "temporal",
    "lasso",
    "types-ranges",
    "induction",
    "evaluation",
    "depth",
    "import",
];

pub(super) const TRACE_KIND: &str =
    "trace out of coverage, its kind: a lasso, another temporal trace, or types and ranges";
pub(super) const TRACE_REFUSED_JOB: &str = "trace out of coverage, the reference refuses the job";

fn table(all: &[Events], models: usize) -> (String, BTreeMap<String, usize>) {
    let mut counts: BTreeMap<String, usize> = BTreeMap::new();
    let mut findings: Vec<String> = Vec::new();
    for events in all {
        for (category, detail) in events {
            *counts.entry(category.clone()).or_default() += 1;
            if category.chars().next().is_some_and(char::is_uppercase) {
                findings.push(format!("{category}: {detail}"));
            }
        }
    }
    let mut text = format!(
        "check 2 of the counterexample certificate: models with an expect line under {}: {models}\n",
        FOLDERS.join(", ")
    );
    for (category, count) in &counts {
        text.push_str(&format!("{count:6}  {category}\n"));
    }
    text.push_str(&format!("findings: {}\n", findings.len()));
    for line in &findings {
        text.push_str(&format!("  {line}\n"));
    }
    (text, counts)
}

fn count_at_four(counts: &BTreeMap<String, usize>, prefix: &str) -> usize {
    counts
        .iter()
        .filter(|(category, _)| category.starts_with(prefix) && category.ends_with(FOUR_WORKERS))
        .map(|(_, count)| count)
        .sum()
}

fn count(counts: &BTreeMap<String, usize>, prefix: &str) -> usize {
    counts
        .iter()
        .filter(|(category, _)| category.starts_with(prefix))
        .map(|(_, count)| count)
        .sum()
}

fn trace_kind_differences<'a>(
    claims: impl Iterator<Item = &'a str>,
) -> (Vec<&'a str>, std::collections::BTreeSet<&'static str>) {
    let mut allowed: std::collections::BTreeSet<_> = BASELINE_TRACE_KINDS.lines().collect();
    assert_eq!(BASELINE_TRACE_KINDS.lines().count(), CEILING_TRACE_KIND);
    assert_eq!(allowed.len(), CEILING_TRACE_KIND);
    assert!(allowed.insert(ORDERS_LASSO));
    let unexpected = claims.filter(|claim| !allowed.remove(*claim)).collect();
    (unexpected, allowed)
}

fn refused_trace_differences<'a>(
    claims: impl Iterator<Item = &'a str>,
) -> (Vec<&'a str>, std::collections::BTreeSet<&'static str>) {
    let mut allowed: std::collections::BTreeSet<_> = REFUSED_JOB_TRACES.lines().collect();
    assert_eq!(allowed.len(), REFUSED_JOB_TRACES.lines().count());
    let unexpected = claims.filter(|claim| !allowed.remove(*claim)).collect();
    (unexpected, allowed)
}

#[test]
fn refused_trace_inventory_rejects_substitution_and_loss() {
    let rows: Vec<_> = REFUSED_JOB_TRACES.lines().collect();
    let (&removed, kept) = rows.split_last().unwrap();
    let unknown = removed.replace("\tmain\tmain\t", "\tmain\tother\t");
    let wrong_diagnostic = removed.replace("the reader wants {", "the reader wants =>");
    assert_ne!(unknown, removed);
    assert_ne!(wrong_diagnostic, removed);
    let (unexpected, missing) = refused_trace_differences(rows.iter().copied());
    assert!(unexpected.is_empty() && missing.is_empty());
    assert_eq!(
        refused_trace_differences(kept.iter().copied()),
        (Vec::<&str>::new(), [removed].into())
    );
    for replacement in [kept[0], &unknown, &wrong_diagnostic] {
        assert_eq!(
            refused_trace_differences(kept.iter().copied().chain([replacement])),
            (vec![replacement], [removed].into())
        );
    }
}

#[test]
fn the_reference_checks_the_models() {
    let Some(bin) = reference_for("the_reference_checks_the_models") else {
        return;
    };
    let models: Vec<PathBuf> = models_with_expect(&FOLDERS)
        .into_iter()
        .filter(|model| !model.starts_with(WIDE_FOLDER))
        .collect();
    let folder = out_folder("models");
    let indexed: Vec<(usize, PathBuf)> = models.iter().cloned().enumerate().collect();
    let all = parallel(&indexed, 4, |(at, model)| {
        one_model(&bin, &folder, *at, model)
    });
    let (mut text, counts) = table(&all, models.len());
    text.push_str(&format!(
        "talia-ref --trace: {} runs, {} ms in all (the sum of the wall times, 4 threads)\n",
        TRACE_RUNS.load(std::sync::atomic::Ordering::Relaxed),
        TRACE_MICROS.load(std::sync::atomic::Ordering::Relaxed) / 1000
    ));
    let table_path = certificate_output().join("coverage.txt");
    std::fs::write(&table_path, &text).unwrap();
    let mut details: Vec<String> = all
        .iter()
        .flatten()
        .map(|(category, detail)| format!("{category}\t{detail}"))
        .collect();
    details.sort();
    let details_path = table_path.with_file_name("details.txt");
    std::fs::write(&details_path, details.join("\n") + "\n").unwrap();
    eprintln!("{text}");
    let findings = counts
        .iter()
        .filter(|(category, _)| category.chars().next().is_some_and(char::is_uppercase))
        .map(|(_, count)| count)
        .sum::<usize>();
    assert_eq!(
        findings,
        0,
        "findings of check 2 (table: {})\n{text}",
        table_path.display()
    );
    let events: Vec<&(String, String)> = all.iter().flatten().collect();
    let hit = |prefix: &str, start: &str| {
        events
            .iter()
            .any(|(category, detail)| category.starts_with(prefix) && detail.starts_with(start))
    };
    let stale: Vec<String> = KNOWN
        .iter()
        .filter(|(model, job, _)| {
            !hit("known difference", &format!("{model}: {job}:"))
                && !hit("known difference", &format!("{model}: {job} ("))
        })
        .map(|(model, job, _)| format!("KNOWN {model} {job}"))
        .chain(
            KNOWN_REFUSED
                .iter()
                .filter(|model| {
                    !hit(
                        "model that talia refuses for an invalid expect clause",
                        &format!("{model}: "),
                    )
                })
                .map(|model| format!("KNOWN_REFUSED {model}")),
        )
        .chain(
            KNOWN_ALL_REFUSED
                .iter()
                .filter(|model| !hit(ALL_REFUSED, &format!("{model}: ")))
                .map(|model| format!("KNOWN_ALL_REFUSED {model}")),
        )
        .collect();
    assert!(
        stale.is_empty(),
        "known entries that no longer differ (remove them): {stale:?}\n{text}"
    );
    let kinds = events
        .iter()
        .filter(|(category, _)| category == TRACE_KIND)
        .map(|(_, detail)| detail.as_str());
    let (unexpected, missing) = trace_kind_differences(kinds);
    assert!(
        unexpected.is_empty() && missing.is_empty(),
        "uncovered trace inventory changed: new or duplicate {unexpected:?}; missing {missing:?}\n{text}"
    );
    let refused = events
        .iter()
        .filter(|(category, _)| category.starts_with(TRACE_REFUSED_JOB))
        .map(|(_, detail)| detail.as_str());
    let (unexpected, missing) = refused_trace_differences(refused);
    assert!(
        unexpected.is_empty() && missing.is_empty(),
        "refused-job trace inventory changed: new or duplicate {unexpected:?}; missing {missing:?}\n{text}"
    );
    let read = count(&counts, "model read by the reference");
    let jobs = count(&counts, "job equal") - count_at_four(&counts, "job equal");
    let jobs_at_four = count_at_four(&counts, "job equal");
    let traces = count(&counts, "trace accepted");
    assert!(
        read >= FLOOR_MODELS,
        "models read by the reference: {read} < {FLOOR_MODELS}\n{text}"
    );
    assert!(
        jobs >= FLOOR_JOBS,
        "jobs compared and equal: {jobs} < {FLOOR_JOBS}\n{text}"
    );
    assert!(
        jobs_at_four >= FLOOR_JOBS_AT_FOUR,
        "jobs compared and equal at 4 workers: {jobs_at_four} < {FLOOR_JOBS_AT_FOUR}\n{text}"
    );
    assert!(
        traces >= FLOOR_TRACES,
        "traces accepted: {traces} < {FLOOR_TRACES}\n{text}"
    );
}
