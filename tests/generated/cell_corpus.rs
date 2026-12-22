//! The instance tests by name, and the replay of their findings corpus
//! (`corpus/instances/<NNN-slug>/case.json`). A case names its test, its seed
//! and its signature; `minimized/` holds the files of the minimized model for
//! a reader. The replay builds the model of the seed again and runs the check
//! of the test: an `open` case must still show its signature, a `fixed` case
//! must not. `files` pins the text that the seed gave when the case was
//! written: when the generator changes, the replay says so instead of
//! reading another model.

use std::{fs, path::Path};

use crate::generated::{
    cell_forms::{Kind, build},
    cell_ref,
    cell_tests::{self, Check},
    cell_tests2, cell_tests3, corpus,
    harness::*,
};

fn linked(seed: u64) -> bool {
    seed % 3 == 2
}

fn free(_: u64) -> bool {
    false
}

fn odd(seed: u64) -> bool {
    seed % 2 == 1
}

type Entry = (fn(u64) -> bool, &'static Check);

fn entry(links: fn(u64) -> bool, check: &'static Check) -> Option<Entry> {
    Some((links, check))
}

/// For a test: which seeds get a LINKED entry, and the check.
pub fn registry(test: &str) -> Option<Entry> {
    match test {
        "instance_twins_agree" => entry(linked, &cell_tests::check_twins),
        "instance_jobs_follow_the_cell" => entry(linked, &cell_tests::check_follows),
        "instance_properties_are_not_silent" => entry(linked, &cell_tests::check_silent),
        "mapped_twins_agree" => entry(free, &cell_tests2::check_mapped_twins),
        "nested_twins_agree" => entry(free, &cell_tests2::check_nested_twins),
        "instance_engines_agree" => entry(linked, &cell_tests2::check_engines),
        "shared_run_jobs_keep_their_verdicts" => entry(free, &cell_tests2::check_shared),
        "instance_frame_by_construction" => entry(free, &cell_tests2::check_frame),
        "instance_reports_name_real_things" => entry(linked, &cell_tests2::check_names),
        "temporal_read_of_a_stuck_instance" => entry(free, &cell_tests2::check_temporal_read),
        "constraint_with_fairness_records" => entry(free, &cell_tests2::check_constraint),
        "binder_writings_agree" => entry(odd, &cell_tests3::check_binders),
        "use_writings_agree" => entry(linked, &cell_tests3::check_uses),
        "assert_twins_agree" => entry(linked, &cell_tests3::check_asserts),
        "indexed_reach_has_index_results" => entry(odd, &cell_tests3::check_reach),
        "reference_agrees" => entry(linked, &cell_ref::check_reference),
        _ => None,
    }
}

/// The text of the cell and of its indexed entry for a seed: what `files` pins.
fn pin(test: &str, seed: u64) -> String {
    let (is_linked, _) = registry(test).unwrap();
    let (cell, shape) = cell_tests::case(seed, is_linked(seed));
    let form = build(&cell, &shape.with(Kind::Indexed));
    form.files
        .iter()
        .map(|(path, text)| format!("----- {path}\n{text}"))
        .collect()
}

/// Replays each case under `corpus/instances`; `TALIA_GEN_CORPUS` filters by id.
pub fn run() {
    let cfg = Config::from_env("instance_corpus", 4);
    let filter = std::env::var("TALIA_GEN_CORPUS").unwrap_or_default();
    let root = corpus::root().join("instances");
    let mut dirs: Vec<_> = fs::read_dir(&root)
        .map(|entries| entries.flatten().map(|e| e.path()).collect())
        .unwrap_or_default();
    dirs.sort();
    let mut wrong = Vec::new();
    let mut ran = 0;
    for dir in dirs.iter().filter(|d| d.is_dir()) {
        let id = format!("instances/{}", dir.file_name().unwrap().to_string_lossy());
        if !id.contains(&filter) {
            continue;
        }
        match replay(&cfg, dir) {
            Ok(()) => ran += 1,
            Err(message) => wrong.push(format!("{id}: {message}")),
        }
    }
    eprintln!(
        "instance_corpus: {ran} cases as recorded, {} not",
        wrong.len()
    );
    assert!(wrong.is_empty(), "instance_corpus:\n{}", wrong.join("\n"));
}

fn replay(cfg: &Config, dir: &Path) -> Result<(), String> {
    let text = fs::read_to_string(dir.join("case.json")).map_err(|e| e.to_string())?;
    let case: serde_json::Value = serde_json::from_str(&text).map_err(|e| e.to_string())?;
    let field = |name: &str| {
        case[name]
            .as_str()
            .map(str::to_string)
            .ok_or(format!("case.json has no {name}"))
    };
    let (test, signature, status) = (field("test")?, field("signature")?, field("status")?);
    let seed = case["seed"].as_u64().ok_or("case.json has no seed")?;
    let (is_linked, check) = registry(&test).ok_or(format!("unknown test {test}"))?;
    let pinned = fs::read_to_string(dir.join("files.txt")).map_err(|e| e.to_string())?;
    if pinned != pin(&test, seed) {
        return Err("the generator gives another model for the seed: pin the case again".into());
    }
    let engines: Vec<String> = case["engines"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|e| e.as_str().map(str::to_string))
        .collect();
    let (cell, shape) = cell_tests::case(seed, is_linked(seed));
    let work = cfg.work.join(dir.file_name().unwrap());
    let found = check(cfg, &cell, &shape, &work, &engines, &Stats::default());
    let _ = fs::remove_dir_all(&work);
    let shows = found.iter().any(|f| f.signature == signature);
    match (status.as_str(), shows) {
        ("open", true) | ("fixed", false) => Ok(()),
        ("open", false) => Err(format!("open, and the signature is gone: {signature}")),
        ("fixed", true) => Err(format!("fixed, and the signature is back: {signature}")),
        (other, _) => Err(format!("unknown status {other}")),
    }
}

/// Writes `files.txt` for a new case: `TALIA_GEN_PIN=<test>:<seed>:<folder>`.
pub fn write_pin() {
    let Ok(spec) = std::env::var("TALIA_GEN_PIN") else {
        return;
    };
    let parts: Vec<&str> = spec.splitn(3, ':').collect();
    let [test, seed, folder] = parts.as_slice() else {
        panic!("TALIA_GEN_PIN=<test>:<seed>:<folder>");
    };
    let text = pin(test, seed.parse().expect("seed"));
    fs::write(Path::new(folder).join("files.txt"), text).unwrap();
}
