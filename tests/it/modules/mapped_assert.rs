use std::collections::BTreeMap;
use talia::{backend, check, modules};

fn cell(after: &str, next: usize) -> String {
    format!(
        "pub state n: Int\ninit {{ n = 0 }}\npub action go(k: Int) {{\n  require n == 0 && k in 1..2\n  assert not_two {{ k != 2 }}\n{after}  next {{ n' = {next} }}\n}}\nstep {{ choose k in 1..2 {{ go(k) }} }}\nspec main {{ allow Deadlock }}\n"
    )
}

const MODEL: &str = "use cell\nstate x: Int\ninit { x = 0 }\ninst a = cell() maps { n = x }\naction up {\n  require x == 0\n  next { x' = 1 }\n}\nstep { up }\nspec main {\n  refines a\n  allow Deadlock\n}\n";

fn models() -> Vec<(&'static str, String, &'static str)> {
    vec![
        ("require-after", cell("  require k != 2\n", 1), "Holds"),
        ("assert-last", cell("", 1), "Holds"),
        ("other-value", cell("", 2), "Counterexample"),
        (
            "expect-names-the-assert",
            cell("", 1).replace(
                "spec main { allow Deadlock }",
                "spec main {\n  allow Deadlock\n  expect Counterexample for not_two\n}",
            ),
            "Holds",
        ),
    ]
}

#[test]
fn the_refinement_module_has_no_assert_flag() {
    for (name, cell, _) in models() {
        let provider = modules::FileMapProvider::new(BTreeMap::from([
            ("cell.tal".to_string(), cell),
            ("model.tal".to_string(), MODEL.to_string()),
        ]))
        .unwrap();
        let loaded = modules::load(&provider, "model.tal").unwrap();
        let checked = check::check_with_names(loaded.declarations, loaded.names).unwrap();
        let compilation = backend::compile(&checked, "Model").unwrap();
        let (_, nested) = compilation
            .artifacts
            .modules
            .iter()
            .find(|(module, _)| module == "TaliaRefinementModule_a")
            .expect("the refinement module");
        assert!(!nested.contains("talia__assert__"), "{name}:\n{nested}");
    }
}

mod tool_tlc {
    use super::*;
    use crate::support;
    use std::{fs, process::Command};

    fn verdict(directory: &std::path::Path, engine: &str) -> String {
        let output = Command::new(env!("CARGO_BIN_EXE_talia"))
            .arg("check")
            .arg(directory.join("model.tal"))
            .args(["--engine", engine, "--json", "--timeout", "300"])
            .args(["--memory-limit", "2667"])
            .args(match engine {
                "symbolic" => &["--length", "6"][..],
                "tlc" => &["--workers", "1"][..],
                _ => &[][..],
            })
            .output()
            .unwrap();
        let Ok(report) = serde_json::from_slice::<serde_json::Value>(&output.stdout) else {
            return format!("no report: {}", String::from_utf8_lossy(&output.stderr));
        };
        report["jobs"]
            .as_array()
            .unwrap()
            .iter()
            .find(|job| job["property"] == "a")
            .map_or_else(
                || "no job a".to_string(),
                |job| job["actual"].as_str().unwrap().to_string(),
            )
    }

    #[test]
    fn refines_has_one_verdict_on_the_three_engines() {
        let test = "refines_has_one_verdict_on_the_three_engines";
        if support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
            || support::skip_without("Z3", talia::symbolic::solver::discover().is_ok(), test)
        {
            return;
        }
        let root = std::env::temp_dir().join(format!("talia-mapped-assert-{}", std::process::id()));
        let mut differences = Vec::new();
        for (name, cell, expected) in models() {
            let directory = root.join(name);
            fs::create_dir_all(&directory).unwrap();
            fs::write(directory.join("cell.tal"), cell).unwrap();
            fs::write(directory.join("model.tal"), MODEL).unwrap();
            for engine in ["native", "tlc", "symbolic"] {
                let actual = verdict(&directory, engine);
                let same = actual == expected
                    || (engine == "symbolic" && actual == "BoundedHolds" && expected == "Holds");
                if !same {
                    differences.push(format!("{name} on {engine}: {actual}, by hand {expected}"));
                }
            }
        }
        let _ = fs::remove_dir_all(&root);
        assert!(differences.is_empty(), "{}", differences.join("\n"));
    }
}
