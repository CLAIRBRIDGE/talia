use super::*;
use talia::tla_input::intern;

const TWO: &str = "two or more elements meet the condition of this CHOOSE";

fn tlc_module_orders(spec: &str) -> (Vec<String>, Vec<String>) {
    let (java, jar) = talia::trace::discover().unwrap();
    let folder = new_folder(&format!("intern-{spec}"));
    std::fs::create_dir_all(&folder).unwrap();
    let output = std::process::Command::new(java)
        .arg("-cp")
        .arg(&jar)
        .args(["tlc2.TLC", "-workers", "1", "-metadir"])
        .arg(folder.join("states"))
        .arg("-config")
        .arg(fixture(&format!("{spec}.cfg")))
        .arg(fixture(&format!("{spec}.tla")))
        .current_dir(&folder)
        .output()
        .unwrap();
    let _ = std::fs::remove_dir_all(&folder);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let parsed = stdout
        .lines()
        .filter_map(|line| line.strip_prefix("Parsing file "))
        .map(|path| {
            let stem = Path::new(path.trim()).file_stem().unwrap();
            stem.to_string_lossy().into_owned()
        })
        .collect();
    let semantic = stdout
        .lines()
        .filter_map(|line| line.strip_prefix("Semantic processing of module "))
        .map(|name| name.trim().to_string())
        .collect();
    (parsed, semantic)
}

#[test]
fn the_module_orders_of_the_name_order_are_tlcs() {
    if !tlc_available("the_module_orders_of_the_name_order_are_tlcs") {
        return;
    }
    for spec in ["IonS1", "IonS2", "IonS3"] {
        let tla = fixture(&format!("{spec}.tla"));
        let order = intern::of_files_with(&tla, &fixture(&format!("{spec}.cfg")), None)
            .unwrap_or_else(|refusal| panic!("{spec}: {}", refusal.message));
        let (parsed, semantic) = tlc_module_orders(spec);
        assert_eq!(order.parsed, parsed, "{spec}");
        assert_eq!(order.semantic, semantic, "{spec}");
    }
}

#[test]
fn choose_over_values_that_tlc_orders_by_value_agrees_with_tlc() {
    if !tlc_available("choose_over_values_that_tlc_orders_by_value_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "ChD2Fn",
        "ChD2Fn.cfg",
        &[("Picked", "holds", Some(1)), ("deadlock", "holds", Some(1))],
    );
    assert_equal(
        "ChD2Seq",
        "ChD2Seq.cfg",
        &[("Picked", "holds", Some(1)), ("deadlock", "holds", Some(1))],
    );
    assert_equal(
        "ChBool",
        "ChBool.cfg",
        &[("Picked", "holds", Some(1)), ("deadlock", "holds", Some(1))],
    );
}

#[test]
fn choose_with_one_element_that_meets_the_condition_agrees_with_tlc() {
    if !tlc_available("choose_with_one_element_that_meets_the_condition_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "ChOneStr",
        "ChOneStr.cfg",
        &[("Both", "holds", Some(2)), ("deadlock", "holds", Some(2))],
    );
    assert_equal(
        "ChOneRec",
        "ChOneRec.cfg",
        &[("Small", "holds", Some(2)), ("deadlock", "holds", Some(2))],
    );
}

#[test]
fn choose_over_the_values_of_a_symmetric_set_is_refused_and_other_values_import() {
    super::forms15::refused(
        "ChSymPick",
        "ChSymPick.cfg",
        &super::forms15::place("ChSymPick", "8:13"),
        "CHOOSE over values of a set that SYMMETRY permutes (census CH3 under SYMMETRY)",
    );
    let stderr = super::forms15::imported("ChSymOther", "ChSymOther.cfg");
    assert!(!stderr.contains("internal error"), "{stderr}");
}

#[test]
fn choose_over_an_integer_and_a_model_value_is_refused_at_its_typing() {
    super::forms15::refused(
        "ChSum",
        "ChSum.cfg",
        &super::forms15::place("ChSum", "6:10"),
        "the model value M is used as an integer (typing class T2, rule TY4)",
    );
}

fn assert_native_stops_at_the_check(spec: &str, cfg: &str, jobs: &[&str]) -> serde_json::Value {
    let report = judge(spec, cfg);
    for row in report["rows"].as_array().unwrap() {
        if !jobs.is_empty() && !jobs.iter().any(|job| row["job"] == *job) {
            assert_eq!(row["equal"], true, "{spec}: {report:#}");
            continue;
        }
        assert_eq!(row["native"]["verdict"], "error", "{spec}: {report:#}");
        let detail = row["native"]["detail"].as_str().unwrap_or_default();
        assert!(
            detail.contains(TWO) && detail.contains(&format!("{spec}.tla:")),
            "{spec}: {report:#}"
        );
    }
    report
}

#[test]
fn choose_with_two_elements_that_meet_the_condition_stops_at_run_time() {
    if !tlc_available("choose_with_two_elements_that_meet_the_condition_stops_at_run_time") {
        return;
    }
    let report = assert_native_stops_at_the_check("ChStrNat", "ChStrNat.cfg", &[]);
    assert_eq!(report["rows"][0]["tlc"]["verdict"], "holds", "{report:#}");
    let report = assert_native_stops_at_the_check("ChD2Scoped", "ChD2Scoped.cfg", &[]);
    assert_eq!(report["rows"][0]["tlc"]["verdict"], "holds", "{report:#}");
    assert_native_stops_at_the_check("RefuseChoose", "RefuseChoose.cfg", &[]);
    let report =
        assert_native_stops_at_the_check("RefuseChooseRec", "RefuseChooseRec.cfg", &["Inv"]);
    assert_eq!(report["rows"][0]["tlc"]["states"], 2, "{report:#}");
}

#[test]
fn choose_with_no_element_that_meets_the_condition_stops_in_both() {
    if !tlc_available("choose_with_no_element_that_meets_the_condition_stops_in_both") {
        return;
    }
    let report = judge("ChNone", "ChNone.cfg");
    for row in report["rows"].as_array().unwrap() {
        assert_eq!(row["tlc"]["verdict"], "error", "{report:#}");
        assert_eq!(row["native"]["verdict"], "error", "{report:#}");
        assert_eq!(row["places"], "equal", "{report:#}");
        let detail = row["native"]["detail"].as_str().unwrap_or_default();
        assert!(
            detail.contains("ChNone.tla:5:13: no element meets the condition of this CHOOSE"),
            "{report:#}"
        );
    }
}
