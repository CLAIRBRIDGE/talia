use std::{
    fs,
    path::{Path, PathBuf},
};

use serde_json::{Value, json};

use crate::{
    diff::{ModelResult, Options, Scope, evaluate_files},
    oracle::{Class, Finding},
};

pub const AREA: &str = "fuzz_diff";

pub fn crate_version() -> &'static str {
    include_str!("../../../Cargo.toml")
        .lines()
        .find_map(|line| line.strip_prefix("version = \""))
        .and_then(|rest| rest.strip_suffix('"'))
        .expect("the root Cargo.toml has a version line")
}

pub fn fixed_in_error(id: &str, value: Option<&str>) -> Option<String> {
    let value = value.unwrap_or("");
    let hex_run = |part: &str| part.len() >= 7 && part.bytes().all(|b| b.is_ascii_hexdigit());
    let (core, suffix) = value.split_once('-').unwrap_or((value, ""));
    let numbers: Vec<&str> = core.split('.').collect();
    let version = numbers.len() == 3
        && numbers
            .iter()
            .all(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
        && (!value.contains('-')
            || suffix.split('.').all(|part| {
                !part.is_empty()
                    && part.bytes().all(|b| b.is_ascii_alphanumeric())
                    && !hex_run(part)
            }));
    (hex_run(value) || !version).then(|| {
        format!(
            "{id}: fixed_in {value:?} must be the release that ships the fix, as Cargo.toml's version \
             (for example \"1.0.0-beta.1\"), not a commit"
        )
    })
}

pub fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/generated/corpus")
        .join(AREA)
}

pub fn signature(finding: &Finding) -> String {
    format!("{}: {}", finding.class.label(), finding.cause)
}

fn failure_mode(class: Class) -> &'static str {
    match class {
        Class::WrongAnswer => "wrong-verdict",
        Class::Crash | Class::Killed => "compiler-crash",
        Class::OldNew => "cli-inconsistent",
        Class::RefusedHiddenName | Class::Refused => "backend-rejects-valid",
        Class::EngineGap | Class::ToolError => "engine-rejects-emitted",
        Class::NoAnswer | Class::Documented | Class::BySeed => "solver-unknown",
        Class::TimeLimit => "cli-inconsistent",
        Class::Naming => "report-naming",
        Class::Rewrite => "rewrite-changes-result",
        Class::Fmt => "fmt-not-idempotent",
        Class::NotCompared => "tool-result-misread",
    }
}

pub struct Case {
    pub id: String,
    pub dir: PathBuf,
    pub run: String,
    pub length: usize,
    pub timeout_s: u64,
    pub signature: String,
    pub fixed_in: Option<String>,
}

impl Case {
    pub fn engine(&self) -> Option<&str> {
        self.run.split(' ').nth(1).filter(|e| *e != "native")
    }
}

fn sorted_dirs(dir: &Path) -> Vec<PathBuf> {
    let mut dirs: Vec<PathBuf> = fs::read_dir(dir)
        .map(|entries| {
            entries
                .flatten()
                .map(|e| e.path())
                .filter(|p| p.is_dir())
                .collect()
        })
        .unwrap_or_default();
    dirs.sort();
    dirs
}

pub fn model_files(dir: &Path) -> Vec<(String, String)> {
    let mut files: Vec<(String, String)> = fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|e| e == "tal"))
        .map(|p| {
            let name = p.file_name().unwrap().to_string_lossy().to_string();
            (name, fs::read_to_string(&p).unwrap())
        })
        .collect();
    files.sort_by_key(|(name, _)| (name != "main.tal", name.clone()));
    assert!(
        files.first().is_some_and(|(name, _)| name == "main.tal"),
        "{}: no main.tal",
        dir.display()
    );
    files
}

pub fn load() -> Vec<Case> {
    sorted_dirs(&root())
        .into_iter()
        .map(|dir| {
            let name = dir.file_name().unwrap().to_string_lossy().to_string();
            let id = format!("{AREA}/{name}");
            let text = fs::read_to_string(dir.join("case.json"))
                .unwrap_or_else(|e| panic!("{id}: case.json: {e}"));
            let json: Value =
                serde_json::from_str(&text).unwrap_or_else(|e| panic!("{id}: case.json: {e}"));
            let text = |key: &str| {
                json[key]
                    .as_str()
                    .unwrap_or_else(|| panic!("{id}: case.json needs a string \"{key}\""))
                    .to_string()
            };
            assert_eq!(text("id"), id, "{id}: \"id\" must match the folder");
            let fixed_in = match text("status").as_str() {
                "open" => None,
                "fixed" => {
                    let value = json["fixed_in"].as_str();
                    if let Some(error) = fixed_in_error(&id, value) {
                        panic!("{error}");
                    }
                    value.map(str::to_string)
                }
                other => panic!("{id}: status {other:?} is not \"open\" or \"fixed\""),
            };
            Case {
                run: json["replay"]["run"]
                    .as_str()
                    .unwrap_or("new native")
                    .to_string(),
                length: json["replay"]["length"].as_u64().unwrap_or(5) as usize,
                timeout_s: json["replay"]["timeout"].as_u64().unwrap_or(60),
                signature: text("signature"),
                fixed_in,
                id,
                dir,
            }
        })
        .collect()
}

pub fn signatures_now(options: &Options, case: &Case, work: &Path) -> (ModelResult, Vec<String>) {
    let files = model_files(&case.dir);
    let mut options = options.clone();
    options.limits.timeout_s = case.timeout_s;
    let result = evaluate_files(
        &options,
        &files,
        case.length,
        work,
        &Scope::Only(case.run.clone()),
        None,
    );
    let found = result.findings.iter().map(signature).collect();
    (result, found)
}

pub fn replay(options: &Options, case: &Case, work: &Path) -> Result<String, String> {
    let (_, found) = signatures_now(options, case, work);
    let shows = found.contains(&case.signature);
    match (&case.fixed_in, shows) {
        (None, true) => Ok("open, still shows".into()),
        (None, false) => Err(format!(
            "case {} no longer shows its signature: mark it fixed (status fixed, fixed_in <version of the release with the fix>); signatures now: {found:?}",
            case.id
        )),
        (Some(_), false) => Ok("fixed, does not show".into()),
        (Some(version), true) => Err(format!("case {} shows again (fixed in {version})", case.id)),
    }
}

pub fn promote(
    from: &Path,
    finding: &Finding,
    slug: &str,
    length: usize,
    status: Option<&str>,
    note: &str,
    timeout_s: u64,
) -> String {
    let next = sorted_dirs(&root()).len();
    let name = format!("{next:03}-{slug}");
    let dir = root().join(&name);
    fs::create_dir_all(&dir).expect("create the case folder");
    for (path, text) in model_files(from) {
        fs::write(dir.join(path), text).expect("write a model file");
    }
    let engine = finding.run.split(' ').nth(1).unwrap_or("native");
    let mut case = json!({
        "id": format!("{AREA}/{name}"),
        "test": AREA,
        "form": "model",
        "engines": [engine],
        "replay": { "run": finding.run, "length": length, "timeout": timeout_s },
        "signature": signature(finding),
        "failure_mode": failure_mode(finding.class),
        "root": slug,
        "status": if status.is_some() { "fixed" } else { "open" },
        "note": note,
    });
    if let Some(version) = status {
        case["fixed_in"] = json!(version);
    }
    let text = serde_json::to_string_pretty(&case).expect("a case is JSON");
    fs::write(dir.join("case.json"), format!("{text}\n")).expect("write case.json");
    format!("{AREA}/{name}")
}

pub fn fixed_finding(signature: &str) -> Finding {
    let (run, rest) = signature
        .strip_prefix('[')
        .and_then(|s| s.split_once("] "))
        .unwrap_or(("new native", signature));
    let class = ALL_CLASSES
        .iter()
        .copied()
        .find(|c| rest.starts_with(&format!("{}: ", c.label())))
        .unwrap_or_else(|| panic!("no class label at the start of {rest:?}"));
    Finding {
        class,
        cause: rest[class.label().len() + 2..].to_string(),
        run: run.to_string(),
        detail: String::new(),
    }
}

const ALL_CLASSES: [Class; 16] = [
    Class::Documented,
    Class::Fmt,
    Class::Rewrite,
    Class::NotCompared,
    Class::Naming,
    Class::TimeLimit,
    Class::BySeed,
    Class::RefusedHiddenName,
    Class::WrongAnswer,
    Class::Crash,
    Class::Killed,
    Class::OldNew,
    Class::Refused,
    Class::EngineGap,
    Class::ToolError,
    Class::NoAnswer,
];

fn tool_ready(engine: &str) -> bool {
    match engine {
        "tlc" => std::env::var_os("TALIA_TLC_JAR").is_some(),
        "apalache" => std::env::var_os("TALIA_APALACHE").is_some(),
        _ => true,
    }
}

pub fn replay_all(options: &Options, filter: &str) -> (Vec<String>, Vec<String>) {
    let require = std::env::var("TALIA_REQUIRE_TOOLS").is_ok_and(|v| v == "1");
    let cases: Vec<Case> = load()
        .into_iter()
        .filter(|c| c.id.contains(filter))
        .collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let results = std::sync::Mutex::new(Vec::new());
    std::thread::scope(|scope| {
        for worker in 0..options.jobs.min(cases.len()) {
            let (next, results, cases) = (&next, &results, &cases);
            scope.spawn(move || {
                let work = options.out.join(format!("replay{worker}"));
                loop {
                    let n = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                    let Some(case) = cases.get(n) else {
                        break;
                    };
                    let ready = case.engine().is_none_or(tool_ready)
                        && (!case.run.ends_with("seeds") || options.z3.is_some());
                    let verdict = if ready || require {
                        replay(options, case, &work)
                    } else {
                        Ok(format!(
                            "left out: the tool of {} is not installed",
                            case.run
                        ))
                    };
                    results.lock().unwrap().push((n, case.id.clone(), verdict));
                }
                let _ = fs::remove_dir_all(&work);
            });
        }
    });
    let mut results = results.into_inner().unwrap();
    results.sort_by_key(|(n, ..)| *n);
    let mut lines = Vec::new();
    let mut problems = Vec::new();
    for (_, id, verdict) in results {
        match verdict {
            Ok(state) => lines.push(format!("{id}: {state}")),
            Err(problem) => {
                lines.push(format!("{id}: FAIL {problem}"));
                problems.push(problem);
            }
        }
    }
    (lines, problems)
}

#[cfg(test)]
mod tests {
    use super::{crate_version, fixed_in_error};

    #[test]
    fn fixed_in_takes_a_release_version_and_refuses_a_commit() {
        let table = include_str!("../../../tests/fixtures/fixed_in_values.tsv");
        let mut counts = (0, 0);
        for line in table.lines() {
            let (kind, value) = line.split_once('\t').expect("kind<TAB>value");
            let error = fixed_in_error("c", Some(value));
            match kind {
                "valid" => {
                    assert_eq!(error, None, "{value:?}");
                    counts.0 += 1;
                }
                "refused" => {
                    let error = error.unwrap_or_else(|| panic!("{value:?} must be refused"));
                    assert!(
                        error.contains("not a commit") && error.contains("1.0.0-beta.1"),
                        "{error}"
                    );
                    counts.1 += 1;
                }
                other => panic!("{other:?} is not valid or refused"),
            }
        }
        assert!(counts.0 > 0 && counts.1 > 0, "{counts:?}");
        assert!(fixed_in_error("c", None).is_some());
        assert_eq!(fixed_in_error("c", Some(crate_version())), None);
    }
}
