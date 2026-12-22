use super::*;
use std::time::{Duration, Instant};

mod preflight;
mod rows;
use rows::run_limited;

struct Model {
    folder: String,
    module: String,
    cfg: String,
    runtime: Option<u64>,
}

fn env_number(name: &str, default: u64) -> u64 {
    std::env::var(name)
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(default)
}

fn report_dir() -> PathBuf {
    let folder = std::env::var_os("TALIA_TLA_CENSUS_OUT")
        .filter(|path| !path.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("target/tlaimport"));
    std::fs::create_dir_all(&folder).unwrap();
    folder
}

fn runtime(examples: &Path, folder: &str, cfg: &str) -> Option<u64> {
    let text = std::fs::read_to_string(examples.join(folder).join("manifest.json")).ok()?;
    let manifest: serde_json::Value = serde_json::from_str(&text).ok()?;
    let wanted = format!("specifications/{folder}/{cfg}");
    for module in manifest["modules"].as_array()? {
        for model in module["models"].as_array().into_iter().flatten() {
            if model["path"].as_str() == Some(wanted.as_str()) {
                let parts: Vec<u64> = model["runtime"]
                    .as_str()?
                    .split(':')
                    .map(|part| part.parse().ok())
                    .collect::<Option<_>>()?;
                return Some(parts.iter().fold(0, |total, part| total * 60 + part));
            }
        }
    }
    None
}

fn models(examples: &Path) -> Vec<Model> {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/tla-input/census/models.csv");
    let text = std::fs::read_to_string(path).unwrap();
    let mut lines = text.lines();
    let header: Vec<&str> = lines.next().unwrap().split(',').collect();
    let column = |name: &str| header.iter().position(|field| *field == name).unwrap();
    let (folder, module, cfg, mode) = (
        column("folder"),
        column("module"),
        column("cfg"),
        column("mode"),
    );
    let mut models: Vec<Model> = lines
        .filter_map(|line| {
            let fields: Vec<&str> = line.split(',').collect();
            (fields.get(mode) == Some(&"exhaustive search")).then(|| Model {
                folder: fields[folder].into(),
                module: fields[module].into(),
                cfg: fields[cfg].into(),
                runtime: runtime(examples, fields[folder], fields[cfg]),
            })
        })
        .collect();
    models.sort_by_key(|model| model.runtime.unwrap_or(u64::MAX));
    models
}

const FULL_SIZE: &[&str] = &[
    "CoffeeCan/CoffeeCan3000Beans.cfg",
    "bosco/bosco.cfg",
    "KeyValueStore/MCKVSSafetyMedium.cfg",
];

const MEASURED_SMALL: &[&str] = &["ewd998/EWD998Small.cfg"];

fn copy_tree(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let path = entry.unwrap().path();
        let target = to.join(path.file_name().unwrap());
        if path.is_dir() {
            copy_tree(&path, &target);
        } else {
            std::fs::copy(&path, &target).unwrap();
        }
    }
}

fn assert_census(differences: &[String], failures: &[String]) {
    assert!(
        differences.is_empty() && failures.is_empty(),
        "parity differences against a TLC verdict ({}):\n{}\ncensus gate failures ({}):\n{}",
        differences.len(),
        differences.join("\n"),
        failures.len(),
        failures.join("\n")
    );
}

mod tool_tlc {
    use super::*;

    #[test]
    fn tool_tlc_large_census_models_agree_with_tlc_at_a_smaller_size() {
        let Some(examples) = talia::test_tools::tla_examples::specifications() else {
            eprintln!(
                "tool_tlc_large_census_models_agree_with_tlc_at_a_smaller_size: TALIA_TLA_EXAMPLES is not set; skipped"
            );
            return;
        };
        preflight::judge_tools();
        let folder = report_dir();
        let models = [
            ("bosco", "bosco.tla", "bosco.cfg"),
            ("CoffeeCan", "CoffeeCan.tla", "CoffeeCan3000Beans.cfg"),
            ("KeyValueStore", "MCKVS.tla", "MCKVSSafetyMedium.cfg"),
            ("KeyValueStore", "MCKVS.tla", "MCKVSSafetyLarge.cfg"),
        ];
        let mut table = vec![
            "| spec | smaller cfg | TLC | native | equal |".to_string(),
            "| --- | --- | --- | --- | --- |".to_string(),
        ];
        let mut differences = Vec::new();
        let mut failures = Vec::new();
        for (example, module, cfg) in models {
            let tla = examples.join(example).join(module);
            let cfg_path = fixture(&format!("smaller/{cfg}"));
            assert!(
                tla.is_file() && cfg_path.is_file(),
                "missing census inputs: {tla:?}, {cfg_path:?}"
            );
            let size = std::fs::read_to_string(&cfg_path)
                .unwrap()
                .lines()
                .next()
                .unwrap_or_default()
                .to_string();
            let args = [
                "check",
                tla.to_str().unwrap(),
                "--cfg",
                cfg_path.to_str().unwrap(),
                "--engine",
                "parity",
                "--json",
                "--workers",
                "2",
                "--timeout",
                "120",
            ];
            let rows_path = new_folder(&format!("smaller-rows-{example}-{cfg}"));
            let (code, stdout, stderr) = run_limited(&args, Duration::from_secs(400), &rows_path);
            let decided = rows::read(&rows_path);
            let _ = std::fs::remove_file(&rows_path);
            let report: Option<serde_json::Value> = serde_json::from_str(&stdout).ok();
            let first = crate::support::without_gate(&stderr)
                .lines()
                .next()
                .unwrap_or_default()
                .replace('|', "/");
            let cell = rows::classify(
                report.as_ref(),
                &decided,
                code,
                &first,
                rows::expected(&cfg_path),
                None,
            );
            if cell.different {
                differences.push(format!(
                    "{example}/{module} {cfg}: {}",
                    rows::differences(report.as_ref(), &decided)
                ));
            }
            if cell.fault {
                failures.push(format!("{example}/{module} {cfg}: {}", cell.text));
            }
            let row = format!(
                "| {example}/{module} | {cfg} ({}) | {} | {} | {}{}{} |",
                size.trim_start_matches("\\* "),
                rows::side(report.as_ref(), &decided, "tlc"),
                rows::side(report.as_ref(), &decided, "native"),
                cell.text,
                if cell.places == 0 {
                    String::new()
                } else {
                    format!("; differing error places: {}", cell.places)
                },
                if first.is_empty() {
                    String::new()
                } else {
                    format!("; {first}")
                },
            );
            eprintln!("{row}");
            table.push(row);
            std::fs::write(folder.join("judge-smaller.md"), table.join("\n") + "\n").unwrap();
        }
        assert_census(&differences, &failures);
    }

    #[test]
    fn tool_tlc_census_models_agree_with_tlc() {
        let Some(examples) = talia::test_tools::tla_examples::specifications() else {
            eprintln!(
                "tool_tlc_census_models_agree_with_tlc: TALIA_TLA_EXAMPLES is not set; skipped"
            );
            return;
        };
        preflight::judge_tools();
        let only: Vec<String> = std::env::var("TALIA_TLA_ONLY")
            .unwrap_or_default()
            .split(',')
            .filter(|part| !part.is_empty())
            .map(str::to_string)
            .collect();
        let max_runtime = env_number("TALIA_TLA_MAX_RUNTIME", 60);
        let budget = Duration::from_secs(env_number("TALIA_TLA_BUDGET", 1500));
        let from = env_number("TALIA_TLA_FROM", 0) as usize;
        let count = env_number("TALIA_TLA_COUNT", u64::MAX) as usize;
        let started = Instant::now();
        let store = super::super::judge_store::folder();
        let store_from = store
            .as_deref()
            .map_or(0, super::super::judge_store::log_lines);
        let folder = report_dir();
        let header = [
            "| spec | cfg | upstream TLC runtime (s) | import | TLC | native | equal |",
            "| --- | --- | --- | --- | --- | --- | --- |",
        ];
        let mut table: Vec<String> = header.iter().map(|line| line.to_string()).collect();
        let mut json = Vec::new();
        let mut differences = Vec::new();
        let mut failures = Vec::new();
        let mut replayed = Vec::new();
        let (mut tried, mut equal, mut unjudged, mut pinned) = (0, 0, 0, 0);
        let full_size = std::env::var("TALIA_TLA_FULL_SIZE").is_ok_and(|value| value == "1");
        for model in models(&examples).into_iter().skip(from).take(count) {
            let name = format!("{}/{}", model.folder, model.module);
            let path = format!("{name}/{}", model.cfg);
            if !only.is_empty() && !only.iter().any(|part| path.contains(part.as_str())) {
                continue;
            }
            tried += 1;
            let overlay = Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("tests/fixtures/tla-input/types")
                .join(&model.folder);
            let copy = overlay.is_dir().then(|| {
                let copy = new_folder(&format!("types-{tried}"));
                copy_tree(&examples.join(&model.folder), &copy);
                copy_tree(&overlay, &copy);
                copy
            });
            let base = copy.clone().unwrap_or_else(|| examples.join(&model.folder));
            let tla = base.join(&model.module);
            let cfg = base.join(&model.cfg);
            assert!(
                tla.is_file() && cfg.is_file(),
                "missing census inputs: {tla:?}, {cfg:?}"
            );
            let (tla, cfg) = (tla.to_str().unwrap(), cfg.to_str().unwrap());
            let full = full_size
                && FULL_SIZE.contains(&format!("{}/{}", model.folder, model.cfg).as_str());
            let measured =
                MEASURED_SMALL.contains(&format!("{}/{}", model.folder, model.cfg).as_str());
            let too_large =
                !full && !measured && model.runtime.is_none_or(|seconds| seconds > max_runtime);
            let out_of_time = started.elapsed() > budget;
            let runtime = model
                .runtime
                .map_or("unknown".to_string(), |seconds| seconds.to_string());
            let rows_path = new_folder(&format!("corpus-rows-{tried}"));
            let engine_log = format!("{}.engine.jsonl", rows_path.display());
            let model_started = Instant::now();
            let expected = rows::expected(Path::new(cfg));
            let (code, stdout, stderr) = if too_large || out_of_time {
                let out = new_folder(&format!("corpus-{tried}"));
                let result = run_limited(
                    &["import", tla, "--cfg", cfg, "--out", out.to_str().unwrap()],
                    Duration::from_secs(60),
                    &rows_path,
                );
                let _ = std::fs::remove_dir_all(&out);
                result
            } else {
                let (job_limit, model_limit, workers) = if full {
                    ("1100", 1700, "8")
                } else {
                    ("120", 600, "2")
                };
                let args = [
                    "check",
                    tla,
                    "--cfg",
                    cfg,
                    "--engine",
                    "parity",
                    "--json",
                    "--workers",
                    workers,
                    "--timeout",
                    job_limit,
                    "--engine-log",
                    engine_log.as_str(),
                ];
                run_limited(&args, Duration::from_secs(model_limit), &rows_path)
            };
            let model_ms = model_started.elapsed().as_millis();
            let tlc_ms = rows::tlc_millis(Path::new(&engine_log));
            let _ = std::fs::remove_file(&engine_log);
            let decided = rows::read(&rows_path);
            let _ = std::fs::remove_file(&rows_path);
            let report: Option<serde_json::Value> = serde_json::from_str(&stdout).ok();
            let (tla_path, cfg_path) = (Path::new(tla), Path::new(cfg));
            let replay = super::super::trace_replay::corpus_row(
                &path,
                tla_path,
                cfg_path,
                report.as_ref(),
                &mut replayed,
            );
            failures.extend(replay);
            let first = stderr
                .lines()
                .find(|line| {
                    !line.starts_with("warning:")
                        && !line.starts_with("  ")
                        && !line.starts_with("note:")
                })
                .unwrap_or_default()
                .replace(
                    &format!("{}/", base.display()),
                    &format!("{}/", model.folder),
                )
                .replace(&format!("{}/", examples.display()), "")
                .replace('|', "/");
            if let Some(copy) = &copy {
                let _ = std::fs::remove_dir_all(copy);
            }
            let skipped = (too_large || out_of_time).then_some(if too_large {
                "too large for the timebox"
            } else {
                "out of the time budget of this run"
            });
            let cell = rows::classify(report.as_ref(), &decided, code, &first, expected, skipped);
            if cell.different {
                differences.push(format!(
                    "{path}: {}",
                    rows::differences(report.as_ref(), &decided)
                ));
            }
            if cell.fault {
                failures.push(format!("{path}: {}", cell.text));
            }
            if cell.equal && cell.pinned {
                pinned += 1;
            } else if cell.equal {
                equal += 1;
            } else if !cell.fault && !cell.different && !cell.text.starts_with("refused:") {
                unjudged += 1;
            }
            let places = if cell.places == 0 {
                String::new()
            } else {
                format!("; differing error places: {}", cell.places)
            };
            let row = if cell.text.starts_with("refused:") && !cell.fault {
                format!(
                    "| {name} | {} | {runtime} | {} | | | |",
                    model.cfg, cell.text
                )
            } else {
                let tlc = rows::side(report.as_ref(), &decided, "tlc");
                let native = rows::side(report.as_ref(), &decided, "native");
                if tlc.is_empty() && native.is_empty() {
                    format!(
                        "| {name} | {} | {runtime} | yes | | | {}{places} |",
                        model.cfg, cell.text
                    )
                } else {
                    format!(
                        "| {name} | {} | {runtime} | yes | {tlc} | {native} | {}{places} |",
                        model.cfg, cell.text
                    )
                }
            };
            eprintln!("{row}");
            rows::append_model_time(
                &folder,
                &format!(
                    "{path}\t{}s\t{model_ms} ms\ttlc {tlc_ms} ms\ttalia {} ms\t{}",
                    started.elapsed().as_secs(),
                    model_ms.saturating_sub(u128::from(tlc_ms)),
                    cell.text
                        .chars()
                        .take(80)
                        .collect::<String>()
                        .replace('\t', " "),
                ),
            );
            table.push(row);
            json.push(serde_json::json!({
            "spec": name, "cfg": model.cfg, "runtime": model.runtime, "exit": code,
            "report": report, "decided_rows": decided, "stderr": first,
            "classification": cell.text, "difference": cell.different, "gate_failure": cell.fault,
        }));
            let summary = format!(
                "{equal} of {tried} specs import and agree with TLC 1.7.4 on each verdict and state count ({unjudged} imported but not judged); {pinned} more agree with the pinned 1.8 build of TLC (counted apart)"
            );
            std::fs::write(
                folder.join("judge.md"),
                format!("{summary}\n\n{}\n", table.join("\n")),
            )
            .unwrap();
            std::fs::write(
                folder.join("judge.json"),
                serde_json::to_string_pretty(&json).unwrap(),
            )
            .unwrap();
        }
        eprintln!(
            "{equal} of {tried} specs import and agree with TLC 1.7.4 ({unjudged} not judged); {pinned} more with the pinned 1.8 build"
        );
        if let Some(store) = &store {
            let (hits, tlc_runs, probes) = super::super::judge_store::counts(store, store_from);
            let line = format!(
                "judge store {}: {hits} TLC answers from the store; {tlc_runs} TLC runs and {probes} java version probes started; {} s",
                store.display(),
                started.elapsed().as_secs()
            );
            eprintln!("{line}");
            std::fs::write(folder.join("store.txt"), line + "\n").unwrap();
        }
        super::super::trace_replay::corpus_table(&folder, &replayed);
        assert!(
            tried > 0,
            "no census models selected; check TALIA_TLA_FROM and TALIA_TLA_ONLY"
        );
        assert_census(&differences, &failures);
    }
}
