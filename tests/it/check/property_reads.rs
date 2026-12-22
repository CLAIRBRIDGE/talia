use std::{collections::BTreeMap, path::Path, process::Command};

mod tool_tlc;
mod tool_z3;

const COUNTER: &str = "state n: Int\n\ninit { n = 0 }\n\naction go {\n  require n == 0\n  next { n' = -1 }\n}\n\nstep {\n  choose {\n    go\n    next {}\n  }\n}\n\n";

const WORKERS: &str = "type Worker {\n  W1\n  W2\n}\n\nconst workers = Worker\n\nstate n: Int\n\nstate who: Worker\n\ninit {\n  n = 0\n  choose v in workers { who = v }\n}\n\naction go(k: Worker) {\n  require n == 0\n  next {\n    n' = -1\n    who' = k\n  }\n}\n\nstep {\n  choose {\n    choose k in workers { go(k) }\n    next {}\n  }\n}\n\n";

struct Model {
    name: &'static str,
    text: fn() -> String,
    fails: &'static [&'static str],
}

const MODELS: [Model; 6] = [
    Model {
        name: "always_reads_invariant",
        text: || {
            format!(
                "{COUNTER}invariant ok {{ n >= 0 }}\n\ntemporal keeps {{ always {{ ok }} }}\n\nspec main {{ check keeps }}\n"
            )
        },
        fails: &["keeps"],
    },
    Model {
        name: "invariant_also_checked",
        text: || {
            format!(
                "{COUNTER}invariant ok {{ n >= 0 }}\n\ntemporal keeps {{ always {{ ok }} }}\n\nspec main {{ check ok, keeps }}\n"
            )
        },
        fails: &["ok", "keeps"],
    },
    Model {
        name: "reads_temporal",
        text: || {
            format!(
                "{COUNTER}temporal t1 {{ always {{ n >= 0 }} }}\n\ntemporal keeps {{ t1 }}\n\nspec main {{ check keeps }}\n"
            )
        },
        fails: &["keeps"],
    },
    Model {
        name: "initial_state",
        text: || {
            format!(
                "{}invariant ok {{ n >= 0 }}\n\ntemporal keeps {{ always {{ ok }} }}\n\nspec main {{ check keeps }}\n",
                COUNTER.replace("init { n = 0 }", "init { n = -1 }")
            )
        },
        fails: &["keeps"],
    },
    Model {
        name: "shared_by_place",
        text: || {
            format!(
                "{WORKERS}temporal a {{ always {{ n <= 5 }} && eventually {{ n == 0 }} }}\n\ntemporal b {{ always {{ n >= 0 }} && eventually {{ n == 0 }} }}\n\nspec main {{\n  symmetric workers\n  check a, b\n}}\n"
            )
        },
        fails: &["b"],
    },
    Model {
        name: "shared_by_name",
        text: || {
            format!(
                "{WORKERS}invariant small {{ n <= 5 }}\n\ninvariant ok {{ n >= 0 }}\n\ntemporal a {{ always {{ small }} }}\n\ntemporal b {{ always {{ ok }} }}\n\nspec main {{\n  symmetric workers\n  check a, b\n}}\n"
            )
        },
        fails: &["b"],
    },
];

type Job = (String, Option<i64>);

fn run(folder: &Path, arguments: &[&str]) -> BTreeMap<String, Job> {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .arg(folder.join("main.tal"))
        .args(arguments)
        .args(["--json", "--timeout", "120"])
        .output()
        .unwrap();
    let report: serde_json::Value =
        serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
            panic!(
                "{}: {error}: {}{}",
                folder.display(),
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            )
        });
    let jobs = report["jobs"]
        .as_array()
        .unwrap_or_else(|| panic!("{}: {report}", folder.display()));
    jobs.iter()
        .filter(|job| job["property"] != "<structural>")
        .map(|job| {
            let last = job["trace"]["steps"]
                .as_array()
                .into_iter()
                .flatten()
                .flat_map(|step| step["changes"].as_array().into_iter().flatten())
                .filter(|change| change["path"] == "n")
                .filter_map(|change| change["after"].as_i64())
                .next_back();
            let property = job["property"].as_str().unwrap().to_string();
            (
                property,
                (job["actual"].as_str().unwrap().to_string(), last),
            )
        })
        .collect()
}

pub(super) fn assert_models(arguments: &[&str], holds: &str) {
    let root = crate::support::test_folder("property_reads");
    let mut wrong = Vec::new();
    for model in &MODELS {
        for twin in [false, true] {
            let folder = root.join(format!("{}-{twin}", model.name));
            std::fs::create_dir_all(&folder).unwrap();
            let mut text = (model.text)();
            if twin {
                text = text.replace("-1", "1");
            }
            std::fs::write(folder.join("main.tal"), text).unwrap();
            let jobs = run(&folder, arguments);
            let name = format!("{} twin={twin}", model.name);
            if jobs.is_empty() {
                wrong.push(format!("{name}: no jobs"));
            }
            for (property, (actual, last)) in &jobs {
                let fails = !twin && model.fails.contains(&property.as_str());
                let expected = if fails { "Counterexample" } else { holds };
                if actual != expected {
                    wrong.push(format!("{name}: {property} {actual}, expected {expected}"));
                } else if fails && *last != Some(-1) {
                    wrong.push(format!("{name}: {property} trace ends with n = {last:?}"));
                }
            }
        }
    }
    assert!(wrong.is_empty(), "{arguments:?}:\n{}", wrong.join("\n"));
}

#[test]
fn a_temporal_property_that_reads_a_property_by_name_fails_on_native() {
    assert_models(&["--engine", "native", "--workers", "2"], "Holds");
}
