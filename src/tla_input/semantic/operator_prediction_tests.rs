use super::*;

fn run(name: &str) {
    let cases: Vec<Value> = serde_json::from_str(include_str!(
        "../../../tests/fixtures/tla-input/semantic/predicted6b.json"
    ))
    .unwrap();
    let test = format!("s23_p06_obligations::predictions_b::{name}");
    let mut count = 0;
    let mut snapshots = Vec::new();
    for case in cases.iter().filter(|c| c["test"] == test) {
        count += 1;
        assert_eq!(case["case"], count);
        let evidence = case["evidence"].as_str().unwrap();
        assert!(evidence == "PREDICTION" || evidence.starts_with("MEASURED "));
        let folder = Folder::new();
        for (name, bytes) in case["sources"].as_object().unwrap() {
            fs::write(folder.0.join(name), bytes.as_str().unwrap()).unwrap();
        }
        let path = folder
            .0
            .join(format!("{}.tla", case["module"].as_str().unwrap()));
        super::super::test_modules::keep(&path);
        snapshots.push((case, folder, path));
    }
    assert!(count > 0);
    for (case, _folder, path) in snapshots {
        let source = SourceGraph::produce(&path, profile(&path));
        let scope = ScopeGraph::produce_instances(&source);
        let levels = LevelGraph::produce_obligations(&source, &scope);
        super::super::measured_diagnostics::assert_case(case, &source, &scope, Some(&levels));
    }
}

#[test]
fn unknown_operators_and_controls() {
    run("unknown_operators_and_controls");
}

#[test]
fn source_columns() {
    run("source_columns");
}

#[test]
fn adjacent_module_units() {
    run("adjacent_module_units");
}
