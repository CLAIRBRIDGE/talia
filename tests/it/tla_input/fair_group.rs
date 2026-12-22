use super::*;

fn import_with(spec: &str, cfg: &str, label: &str) -> (String, String) {
    let out = new_folder(label);
    let tla = fixture(&format!("{spec}.tla"));
    let cfg = fixture(cfg);
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--cfg",
        cfg.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(output.status.success(), "{stderr}");
    let text = std::fs::read_to_string(out.join(format!("{spec}.tal"))).unwrap();
    std::fs::remove_dir_all(&out).unwrap();
    (text, stderr)
}

#[test]
fn fairness_on_a_formula_of_actions_is_fair_to_the_group_as_a_whole() {
    let (text, stderr) = import_with("FairGroup", "FairGroupEach.cfg", "group-each");
    assert!(text.contains("fair a_or_b\n"), "{text}");
    assert!(text.contains("action a_or_b("), "{text}");
    assert!(
        !text.contains("fair a_2") && !text.contains("fair b_2"),
        "{text}"
    );
    let step = &text[text.find("step {").unwrap()..];
    assert!(step.contains("a_or_b("), "{step}");
    assert!(
        stderr.contains("is fair to the group action a_or_b as a whole"),
        "{stderr}"
    );
}

#[test]
fn fairness_on_a_named_formula_keeps_the_name_of_the_definition() {
    let (text, stderr) = import_with("FairGroup", "FairGroupNamed.cfg", "group-named");
    assert!(text.contains("fair progress\n"), "{text}");
    assert!(text.contains("action progress {"), "{text}");
    assert!(
        stderr.contains("is fair to the group action progress as a whole"),
        "{stderr}"
    );
    let (text, _) = import_with("FairGroup", "FairGroupStrong.cfg", "group-strong");
    assert!(text.contains("strong fair a_or_b\n"), "{text}");
}

#[test]
fn fairness_on_a_formula_that_next_does_not_take_is_refused() {
    assert_refused(
        "RefuseFairGroup",
        &format!("{}:9:36", fixture("RefuseFairGroup.tla").display()),
        "fairness on a formula that is not built from the actions of Next (census TMP4)",
    );
}

fn tlc_available(test: &str) -> bool {
    !crate::support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
}

fn judged(cfg: &str) -> Vec<(String, String, Option<u64>)> {
    let tla = fixture("FairGroup.tla");
    let cfg_path = fixture(cfg);
    let output = talia(&[
        "check",
        tla.to_str().unwrap(),
        "--cfg",
        cfg_path.to_str().unwrap(),
        "--engine",
        "parity",
        "--json",
        "--workers",
        "1",
        "--timeout",
        "120",
    ]);
    let report: serde_json::Value =
        serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
            panic!(
                "{cfg}: {error}: {}",
                String::from_utf8_lossy(&output.stderr)
            )
        });
    assert_eq!(report["equal"], true, "{cfg}: {report:#}");
    super::trace_replay::replay(&tla, &cfg_path, &report);
    report["rows"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            (
                row["job"].as_str().unwrap().to_string(),
                row["tlc"]["verdict"].as_str().unwrap().to_string(),
                row["tlc"]["states"].as_u64(),
            )
        })
        .collect()
}

mod tool_tlc {
    use super::*;

    #[test]
    fn tool_tlc_fairness_groups_agree_with_tlc() {
        if !tlc_available("tool_tlc_fairness_groups_agree_with_tlc") {
            return;
        }
        for cfg in [
            "FairGroupOr.cfg",
            "FairGroupEach.cfg",
            "FairGroupStrong.cfg",
            "FairGroupNamed.cfg",
            "FairGroupPairs.cfg",
        ] {
            let rows = judged(cfg);
            assert_eq!(rows[0].0, "AllDone", "{cfg}: {rows:?}");
            assert_eq!(rows[0].1, "violated", "{cfg}: {rows:?}");
        }
        let rows = judged("FairGroupGuard.cfg");
        assert_eq!(
            rows[0],
            ("AllDone".to_string(), "holds".to_string(), Some(16)),
            "{rows:?}"
        );
    }
}
