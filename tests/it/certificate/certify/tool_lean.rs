use super::super::reference::{check_traces, reference_for};
use super::*;
use crate::support;

mod tutorial;

fn engine_ready(engine: &str, test: &str) -> bool {
    match engine {
        "tlc" => !support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test),
        "apalache" => {
            !support::skip_without("Apalache", talia::trace::discover_apalache().is_ok(), test)
        }
        "symbolic" => {
            !support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test)
        }
        _ => true,
    }
}

fn certify_with(bin: &Path, entry: &str, engine: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", "--certify", "--json"])
        .args(engine)
        .arg(entry)
        .args(support::tla_flag(entry))
        .env("TALIA_REF_BIN", bin)
        .env("TALIA_REQUIRE_CLEAN_EXIT", "1")
        .output()
        .unwrap()
}

#[test]
fn the_traces_of_each_engine_are_accepted_through_the_flag() {
    let test = "the_traces_of_each_engine_are_accepted_through_the_flag";
    let Some(bin) = reference_for(test) else {
        return;
    };
    for engine in ["native", "tlc", "apalache", "symbolic"] {
        if !engine_ready(engine, test) {
            continue;
        }
        let output = certify_with(&bin, COUNTER, &["--engine", engine]);
        let (_, certificate) = report_of(&output);
        eprintln!(
            "{engine}: {} accepted, {} not checked",
            certificate["accepted"], certificate["not_checked"]
        );
        assert_eq!(output.status.code(), Some(0), "{engine}: {}", text(&output));
        assert_eq!(certificate["rejected"], 0, "{engine}: {certificate}");
        assert_eq!(certificate["error"], 0, "{engine}: {certificate}");
        assert!(
            certificate["accepted"].as_u64().unwrap() >= 2,
            "{engine}: {certificate}"
        );
        assert_eq!(
            certificate["report_sha256"],
            checked_hash(&output.stdout),
            "{engine}"
        );
    }
}

#[test]
fn a_lasso_and_an_import_are_not_checked() {
    let Some(bin) = reference_for("a_lasso_and_an_import_are_not_checked") else {
        return;
    };
    let lasso = "tests/fixtures/certificate/lasso.tal";
    let plain = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", "--engine", "native", "--workers", "1", lasso])
        .output()
        .unwrap();
    let output = certify_with(&bin, lasso, &["--engine", "native", "--workers", "1"]);
    let (_, certificate) = report_of(&output);
    assert_eq!(
        output.status.code(),
        plain.status.code(),
        "{}",
        text(&output)
    );
    let results: Vec<(String, String)> = certificate["traces"]
        .as_array()
        .unwrap()
        .iter()
        .map(|t| {
            (
                t["property"].as_str().unwrap().to_string(),
                format!(
                    "{}{}",
                    t["result"].as_str().unwrap(),
                    t["class"]
                        .as_str()
                        .map(|c| format!(" {c}"))
                        .unwrap_or_default()
                ),
            )
        })
        .collect();
    assert!(
        results.contains(&("reaches_two".into(), "not_checked lasso".into()))
            && results.contains(&("small".into(), "accepted".into())),
        "{results:?}"
    );
    let tla = "tests/fixtures/certificate/imported/Counter.tla";
    let output = certify_with(&bin, tla, &["--engine", "native", "--workers", "1"]);
    support::remove_kept_import(&output.stderr);
    let (_, certificate) = report_of(&output);
    let traces = certificate["traces"].as_array().unwrap();
    assert!(!traces.is_empty(), "{}", text(&output));
    for trace in traces {
        assert_eq!(trace["result"], "not_checked", "{trace}");
        assert_eq!(trace["class"], "import", "{trace}");
    }
}

fn wrapper(
    folder: &Path,
    name: &str,
    real: &Path,
    edit: &str,
    entry: Option<&str>,
    in_place: bool,
) -> PathBuf {
    let given = if in_place {
        "R=\"$3\"".to_string()
    } else {
        "R=\"$3.given\"; cp \"$3\" \"$R\"".to_string()
    };
    let entry = entry.map_or("\"$2\"".to_string(), |entry| format!("'{entry}'"));
    let real = real.canonicalize().unwrap();
    let version = Command::new(&real)
        .arg("--version")
        .output()
        .unwrap()
        .stdout;
    stub(
        folder,
        name,
        &String::from_utf8(version).unwrap(),
        &format!(
            "{given}\n{edit}\nexec '{}' --trace {entry} \"$R\"",
            real.display()
        ),
    )
}

#[test]
fn changed_reports_through_the_flag_are_never_accepted() {
    let Some(bin) = reference_for("changed_reports_through_the_flag_are_never_accepted") else {
        return;
    };
    let folder = out_folder("certify-changed-reports");
    let report = plain_report(COUNTER);
    let small_at = report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .position(|job| job["property"] == "small")
        .unwrap();
    let mut short = report.clone();
    let steps = short["jobs"][small_at]["trace"]["steps"]
        .as_array_mut()
        .unwrap();
    assert!(steps.len() >= 4, "{report}");
    steps.truncate(3);
    let mut witness = report.clone();
    witness["jobs"][small_at]["actual"] = "Witness".into();
    let prepared = |name: &str, value: &Value| {
        let path = folder.join(format!("{name}.json"));
        std::fs::write(&path, value.to_string()).unwrap();
        format!("cp '{}' \"$R\"", path.display())
    };
    let other = Path::new("tests/fixtures/certificate/counter_other.tal")
        .canonicalize()
        .unwrap();
    let cases = [
        (
            "changed-trace",
            wrapper(
                &folder,
                "short",
                &bin,
                &prepared("short", &short),
                None,
                false,
            ),
            "rejected",
            "the last state does not break the property",
        ),
        (
            "changed-in-place",
            wrapper(
                &folder,
                "in-place",
                &bin,
                &prepared("in-place", &short),
                None,
                true,
            ),
            "error",
            "changed before the check ended",
        ),
        (
            "changed-claim",
            wrapper(
                &folder,
                "witness",
                &bin,
                &prepared("witness", &witness),
                None,
                false,
            ),
            "error",
            "did not make",
        ),
        (
            "another-model",
            wrapper(
                &folder,
                "other",
                &bin,
                "",
                Some(other.to_str().unwrap()),
                false,
            ),
            "error",
            "is not the text of a file that the check reads",
        ),
        (
            "truncated",
            wrapper(
                &folder,
                "truncated",
                &bin,
                "head -c 200 \"$R\" > \"$R.part\" && mv \"$R.part\" \"$R\"",
                None,
                false,
            ),
            "error",
            "Talia fault: the checker cannot read the report",
        ),
    ];
    for (case, checker, result, reason) in cases {
        let output = certify(Some(&checker), COUNTER, &["--json"]);
        let (printed, certificate) = report_of(&output);
        assert_eq!(output.status.code(), Some(1), "{case}: {}", text(&output));
        let small = certificate["traces"]
            .as_array()
            .unwrap()
            .iter()
            .find(|t| t["property"] == "small")
            .unwrap()
            .clone();
        assert_eq!(small["result"], result, "{case}: {certificate}");
        let why = small["reason"].as_str().unwrap();
        assert!(why.contains(reason), "{case}: {why}");
        if case == "another-model" {
            assert!(!why.contains("fault"), "{case}: {why}");
            assert_eq!(certificate["accepted"], 0, "{case}: {certificate}");
        }
        if case == "changed-trace" {
            let job = &printed["jobs"][small_at];
            assert_eq!(job["actual"], "ToolError", "{job}");
            assert!(!job["trace"].is_null(), "{job}");
            remove_kept(&certificate);
        } else {
            assert_eq!(
                printed["jobs"][small_at]["actual"], "Counterexample",
                "{case}"
            );
        }
    }
    let mut forged = short.clone();
    forged["certificate"] = serde_json::json!({
        "accepted": 3, "rejected": 0, "error": 0,
        "traces": [{ "property": "small", "result": "accepted" }]
    });
    let forged_path = folder.join("forged-short.json");
    std::fs::write(&forged_path, forged.to_string()).unwrap();
    let lines = check_traces(&bin, Path::new(COUNTER), &forged_path).unwrap();
    let small = lines.iter().find(|line| line.job == "small").unwrap();
    assert!(small.answer.starts_with("rejected("), "{}", small.answer);
}

#[test]
fn the_printed_report_is_checked_again_by_hand() {
    let Some(bin) = reference_for("the_printed_report_is_checked_again_by_hand") else {
        return;
    };
    let folder = out_folder("certify-by-hand");
    let output = certify_with(&bin, COUNTER, &["--engine", "native", "--workers", "1"]);
    let (_, certificate) = report_of(&output);
    assert_eq!(output.status.code(), Some(0), "{}", text(&output));
    let printed = folder.join("printed.json");
    std::fs::write(&printed, &output.stdout).unwrap();
    let lines = check_traces(&bin, Path::new(COUNTER), &printed).unwrap();
    let traces = certificate["traces"].as_array().unwrap();
    assert_eq!(lines.len(), traces.len(), "{certificate}");
    for (line, trace) in lines.iter().zip(traces) {
        assert_eq!(trace["ordinal"], line.ordinal, "{trace}");
        assert_eq!(trace["property"], line.job.as_str(), "{trace}");
        assert_eq!(line.answer, "accepted", "{trace}");
        assert_eq!(trace["result"], "accepted", "{trace}");
    }
    assert_eq!(certificate["report_sha256"], checked_hash(&output.stdout));
    let mut forged: Value = serde_json::from_slice(&output.stdout).unwrap();
    forged["certificate"] = serde_json::json!({
        "accepted": 99, "rejected": 0, "traces": "forged", "result": "accepted"
    });
    let forged_path = folder.join("forged.json");
    std::fs::write(&forged_path, forged.to_string()).unwrap();
    let again = check_traces(&bin, Path::new(COUNTER), &forged_path).unwrap();
    let answers = |lines: &[super::super::reference::TraceLine]| -> Vec<(usize, String)> {
        lines
            .iter()
            .map(|l| (l.ordinal, l.answer.clone()))
            .collect()
    };
    assert_eq!(answers(&again), answers(&lines));
}
