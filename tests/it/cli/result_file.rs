use serde_json::Value;
use std::{fs, path::Path, process::Command};

const COUNTER: &str = "state count: 0..8\ninit { count = 0 }\naction tick {\n  require count < 8\n  \
    next { count' = count + 1 }\n}\nstep { choose { tick } }\ninvariant safe { count <= 8 }\n\
    spec main { allow Deadlock }\nscenario alpha {}\nscenario beta {}\n";

fn folder(test: &str) -> std::path::PathBuf {
    let folder =
        std::env::temp_dir().join(format!("talia-result-file-{}-{test}", std::process::id()));
    let _ = fs::remove_dir_all(&folder);
    fs::create_dir_all(&folder).unwrap();
    folder
}

fn check(dir: &Path, arguments: &[&str]) -> (Option<i32>, Value, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .arg("check")
        .args(arguments)
        .current_dir(dir)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    let report = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{error}: {}{stderr}",
            String::from_utf8_lossy(&output.stdout)
        )
    });
    (output.status.code(), report, stderr)
}

#[test]
fn the_report_records_the_source_text_or_its_hash() {
    let dir = folder("record");
    let lib = "pub const value = 0\n";
    let main = "use lib\nstate x: Int\ninit { x = lib.value }\nstep { next {} }\n\
        invariant safe { x == x }\nspec main {}\n";
    fs::write(dir.join("main.tal"), main).unwrap();
    fs::write(dir.join("lib.tal"), lib).unwrap();
    let (code, report, stderr) = check(&dir, &["main.tal", "--json"]);
    assert_eq!(code, Some(0), "{stderr}");
    let sources = report["sources"].as_array().unwrap();
    assert_eq!(sources.len(), 2, "{report}");
    assert_eq!(sources[0]["file"], "lib.tal");
    assert_eq!(sources[0]["text"], lib);
    assert_eq!(sources[1]["file"], "main.tal");
    assert_eq!(sources[1]["text"], main);
    let (code, hashed, stderr) = check(&dir, &["main.tal", "--json", "--no-source-text"]);
    assert_eq!(code, Some(0), "{stderr}");
    for source in hashed["sources"].as_array().unwrap() {
        assert!(source.get("text").is_none(), "{source}");
        let hash = source["sha256"].as_str().unwrap();
        assert!(
            hash.len() == 64 && hash.bytes().all(|b| b.is_ascii_hexdigit()),
            "{hash}"
        );
    }
    assert_eq!(report["jobs"], hashed["jobs"]);
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args(["check", "main.tal", "--no-source-text"])
        .current_dir(&dir)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_graph_folder_holds_the_run_and_the_source_of_its_report() {
    let dir = folder("graph-dir");
    fs::write(dir.join("m.tal"), COUNTER).unwrap();
    let arguments = ["m.tal", "--json", "--graph-dir", "g", "--scenario", "alpha"];
    let (code, report, stderr) = check(&dir, &arguments);
    assert_eq!(code, Some(0), "{stderr}");
    assert!(report.get("graph").is_none(), "{report}");
    assert_eq!(report["graph_dir"], "g");
    let run = report["graph_run"].as_str().unwrap();
    let meta: Value =
        serde_json::from_str(&fs::read_to_string(dir.join("g/meta.json")).unwrap()).unwrap();
    assert_eq!(meta["run"], run);
    assert_eq!(meta["sources"], report["sources"]);
    assert_eq!(meta["states"], 9);
    let mut names: Vec<String> = fs::read_dir(dir.join("g"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    assert_eq!(names, ["meta.json", "states.parquet", "steps.parquet"]);
    let (_, again, _) = check(
        &dir,
        &[
            "m.tal",
            "--json",
            "--deterministic",
            "--graph-dir",
            "g",
            "--scenario",
            "alpha",
        ],
    );
    let (_, again_two, _) = check(
        &dir,
        &[
            "m.tal",
            "--json",
            "--deterministic",
            "--graph-dir",
            "g",
            "--scenario",
            "alpha",
        ],
    );
    assert_eq!(again["graph_run"], again_two["graph_run"]);
    assert_eq!(again, again_two);
    fs::write(dir.join("m.tal"), COUNTER.replace("count < 8", "count < 7")).unwrap();
    let (_, other, _) = check(
        &dir,
        &["m.tal", "--json", "--graph-dir", "g", "--scenario", "alpha"],
    );
    assert_ne!(other["graph_run"], again["graph_run"]);
    let (_, stopped, _) = check(
        &dir,
        &["m.tal", "--json", "--graph-dir", "h", "--max-states", "2"],
    );
    assert_eq!(stopped["graph_omitted"], "incomplete", "{stopped}");
    assert!(!dir.join("h").exists());
    fs::remove_dir_all(&dir).unwrap();
}

#[test]
fn a_graph_folder_that_cannot_be_written_keeps_the_verdict() {
    let dir = folder("write-failed");
    fs::write(dir.join("m.tal"), COUNTER).unwrap();
    fs::write(dir.join("a-file"), "").unwrap();
    fs::create_dir_all(dir.join("mine")).unwrap();
    fs::write(dir.join("mine/notes.txt"), "keep").unwrap();
    for target in ["a-file/g", "mine"] {
        let (code, report, stderr) = check(&dir, &["m.tal", "--json", "--graph-dir", target]);
        assert_eq!(code, Some(2), "{target}: {stderr}");
        assert_eq!(report["graph_omitted"], "write_failed", "{report}");
        assert!(
            report["jobs"]
                .as_array()
                .unwrap()
                .iter()
                .any(|job| job["actual"] == "Holds")
        );
        assert!(
            stderr.contains("graph folder") && stderr.contains(target),
            "{stderr}"
        );
    }
    assert_eq!(
        fs::read_to_string(dir.join("mine/notes.txt")).unwrap(),
        "keep"
    );
    fs::remove_dir_all(&dir).unwrap();
}
