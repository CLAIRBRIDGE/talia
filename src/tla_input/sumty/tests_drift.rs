use super::super::emit::emit;
use super::super::infer_plan::COVERAGE;
use std::fs;
use std::path::{Path, PathBuf};

fn coverage(tla: &Path, cfg: &Path) -> Option<(usize, usize, Option<String>)> {
    let model = crate::tla_input::load::load(tla, cfg).ok()?;
    if !super::declares_sum(&model) {
        return None;
    }
    COVERAGE.with(|count| count.set((0, 0)));
    let refusal = emit(&model).err().map(|refusal| refusal.to_string());
    let (visited, untyped) = COVERAGE.with(|count| count.get());
    Some((visited, untyped, refusal))
}

fn sorted(dir: &Path, extension: &str) -> Vec<PathBuf> {
    let mut found: Vec<PathBuf> = fs::read_dir(dir)
        .map(|entries| entries.flatten().map(|entry| entry.path()).collect())
        .unwrap_or_default();
    found.retain(|path| path.extension().is_some_and(|ext| ext == extension));
    found.sort();
    found
}

fn stem(path: &Path) -> String {
    path.file_stem()
        .unwrap_or_default()
        .to_string_lossy()
        .into_owned()
}

fn copy_tree(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap().flatten() {
        let target = to.join(entry.file_name());
        if entry.path().is_dir() {
            copy_tree(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).unwrap();
        }
    }
}

#[test]
fn inference_visits_only_nodes_that_the_solver_typed() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/tla-input");
    let mut on_path = Vec::new();
    for dir in [root.clone(), root.join("optflow")] {
        let cfgs = sorted(&dir, "cfg");
        for tla in sorted(&dir, "tla") {
            let module = stem(&tla);
            for cfg in cfgs.iter().filter(|cfg| stem(cfg).starts_with(&module)) {
                let Some((visited, untyped, refusal)) = coverage(&tla, cfg) else {
                    continue;
                };
                assert_eq!(
                    untyped,
                    0,
                    "{}: {untyped} of {visited} nodes untyped by the solver ({refusal:?})",
                    cfg.display()
                );
                if visited > 0 {
                    on_path.push(stem(cfg));
                }
            }
        }
    }
    assert!(on_path.len() >= 9, "{on_path:?}");
    let Some(specifications) = crate::test_tools::tla_examples::specifications() else {
        eprintln!("MCInternalMemory skipped: TALIA_TLA_EXAMPLES is not set");
        return;
    };
    let folder = std::env::temp_dir().join(format!("talia-sumty-drift-{}", std::process::id()));
    let memory = folder.join("CachingMemory");
    copy_tree(
        &specifications.join("SpecifyingSystems/CachingMemory"),
        &memory,
    );
    copy_tree(&root.join("types/SpecifyingSystems/CachingMemory"), &memory);
    let result = coverage(
        &memory.join("MCInternalMemory.tla"),
        &memory.join("MCInternalMemory.cfg"),
    );
    let _ = fs::remove_dir_all(&folder);
    let (visited, untyped, refusal) = result.expect("MCInternalMemory declares a sum");
    assert_eq!(
        (untyped, refusal),
        (0, None),
        "MCInternalMemory: {visited} nodes visited"
    );
    assert!(visited > 0);
}
