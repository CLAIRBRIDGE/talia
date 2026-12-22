use super::*;

#[test]
fn isolated_native_structural_failure_adds_a_types_row() {
    let mut run = Run::new("selected-types");
    let report = run.report();
    assert!(run.calls().contains("--property"));
    let rows = report["rows"].as_array().unwrap();
    assert_eq!(rows.len(), 3, "{report}");
    let types = rows.iter().find(|row| row["job"] == "<types>").unwrap();
    assert_eq!(types["tlc"]["verdict"], "holds");
    assert_eq!(types["native"]["verdict"], "violated");
    assert_eq!(types["judged"], true);
    assert_eq!(types["different"], true);
}

#[test]
fn no_property_deadlock_run_keeps_quiet_structural_failure() {
    let mut run = Run::new("no-property-types");
    std::fs::copy(
        fixture("JudgeIsolationDeadlock.cfg"),
        run.folder.join("model.cfg"),
    )
    .unwrap();
    let report = run.report();
    let rows = report["rows"].as_array().unwrap();
    assert_eq!(rows.len(), 2, "{report}");
    let types = &rows[0];
    assert_eq!(types["job"], "<types>");
    assert_eq!(types["tlc"]["verdict"], "holds");
    assert_eq!(types["native"]["verdict"], "violated");
    assert_eq!(types["different"], true);
    assert_eq!(rows[1]["job"], "deadlock");
    assert_eq!(run.calls().lines().filter(|line| *line == "tlc").count(), 2);
}

#[test]
fn isolated_no_property_states_run_adds_a_types_row() {
    let mut run = Run::new("selected-states-types");
    std::fs::copy(
        fixture("JudgeIsolationStates.cfg"),
        run.folder.join("model.cfg"),
    )
    .unwrap();
    let report = run.report();
    assert!(run.calls().contains("--property <structural>"));
    let rows = report["rows"].as_array().unwrap();
    assert_eq!(rows.len(), 2, "{report}");
    assert_eq!(rows[0]["job"], "<types>");
    assert_eq!(rows[0]["tlc"]["verdict"], "holds");
    assert_eq!(rows[0]["native"]["verdict"], "violated");
    assert_eq!(rows[0]["different"], true);
    assert_eq!(rows[1]["job"], "states");
}
