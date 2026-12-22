use super::*;
use crate::support;

#[test]
fn certify_accepts_the_plain_counterexample_and_leaves_the_mapped_one_not_checked() {
    let test = "certify_accepts_the_plain_counterexample_and_leaves_the_mapped_one_not_checked";
    let checker = std::env::var_os("TALIA_REF_BIN")
        .map(PathBuf::from)
        .filter(|path| path.is_file());
    if support::skip_without(
        "Lean reference talia-ref (TALIA_REF_BIN)",
        checker.is_some(),
        test,
    ) {
        return;
    }
    let output = Command::new(env!("CARGO_BIN_EXE_talia"))
        .args([
            "check",
            "--certify",
            "--json",
            "--engine",
            "native",
            "--workers",
            "1",
        ])
        .arg(model_folder("certify_both").join("main.tal"))
        .env("TALIA_REF_BIN", checker.unwrap())
        .output()
        .unwrap();
    assert_eq!(
        output.status.code(),
        Some(1),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let report: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    let traces = report["certificate"]["traces"].as_array().unwrap();
    let result = |property: &str| {
        traces
            .iter()
            .find(|trace| trace["property"] == property)
            .map(|trace| {
                (
                    trace["result"].as_str().unwrap_or("").to_string(),
                    trace["reason"].as_str().unwrap_or("").to_string(),
                )
            })
    };
    assert_eq!(
        result("mine").map(|(result, _)| result).as_deref(),
        Some("accepted"),
        "{traces:?}"
    );
    let (mapped, reason) = result("c.not_two").expect("a certificate entry for c.not_two");
    assert_eq!(mapped, "not_checked", "{traces:?}");
    assert!(
        reason.contains("an assert of an instance with maps is not in the reference"),
        "{reason}"
    );
}
