use super::*;

fn import(spec: &str, cfg: &str) -> std::process::Output {
    let out = new_folder(cfg);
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
    let _ = std::fs::remove_dir_all(&out);
    output
}

fn import_text(cfg: &str) -> String {
    let out = new_folder(cfg);
    let tla = fixture("FairArg.tla");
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
    let text = std::fs::read_to_string(out.join("FairArg.tal")).unwrap();
    std::fs::remove_dir_all(&out).unwrap();
    text
}

#[test]
fn fairness_on_an_action_with_a_state_argument_is_a_group_of_the_step() {
    let group = |text: &str| -> (String, String) {
        let start = text.find("action give_2(").expect(text) + "action give_2(".len();
        let param = text[start..].split(':').next().unwrap().to_string();
        let body = text[start..].split("\n}").next().unwrap().to_string();
        (param, body)
    };
    let text = import_text("FairArg.cfg");
    assert!(text.contains("fair give_2\n"), "{text}");
    let (p, body) = group(&text);
    assert!(
        body.ends_with(&format!("{{\n  give({p}, held[{p}])")),
        "{text}"
    );
    let step = &text[text.find("step {").unwrap()..];
    assert!(step.contains("give_2("), "{step}");
    let text = import_text("FairArgGuard.cfg");
    let (p, body) = group(&text);
    assert!(
        body.ends_with(&format!("{{\n  require !busy[{p}]\n  give({p}, held[{p}])")),
        "{text}"
    );
    let text = import_text("FairArgNamed.cfg");
    assert!(
        text.contains("fair give_2\n") && !text.contains("fair release"),
        "{text}"
    );
}

#[test]
fn fairness_on_a_state_argument_that_the_import_cannot_place_in_next_is_refused() {
    let unproved = "fairness on an action whose argument reads the state, where the type of the argument does not put each of its values in the set that Next takes it from (census TMP4)";
    for (spec, cfg, place, text) in [
        (
            "RefuseFairArg",
            "RefuseFairArgPrimed.cfg",
            "27:73",
            "fairness on an action whose argument reads the next state (census TMP4)",
        ),
        ("RefuseFairArg", "RefuseFairArgInt.cfg", "28:49", unproved),
        ("RefuseFairArg", "RefuseFairArgFew.cfg", "29:70", unproved),
        (
            "RefuseFairArg",
            "RefuseFairArgLose.cfg",
            "30:63",
            "fairness on a formula that is not built from the actions of Next (census TMP4)",
        ),
        (
            "FairArgStop",
            "FairArgStop.cfg",
            "14:61",
            "fairness on an action whose argument can reach a place where TLC stops: Talia evaluates the argument at the call, TLC only where the action reads it (census TMP4)",
        ),
        (
            "FairArg",
            "FairArgBoth.cfg",
            "49:42",
            "fairness on an action that another fairness formula takes with a state argument (census TMP4)",
        ),
        (
            "GroupPtr",
            "GroupPtr.cfg",
            "16:50",
            "fairness on a formula that is not built from the actions of Next (census TMP4)",
        ),
    ] {
        let output = import(spec, cfg);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(2), "{cfg}: {stderr}");
        let expected = format!(
            "{}:{place}: not supported by talia import yet: {text}",
            fixture(&format!("{spec}.tla")).display()
        );
        assert!(
            stderr.contains(&expected),
            "{cfg}: expected {expected:?} in {stderr}"
        );
    }
}

#[test]
fn fairness_on_the_same_state_node_without_a_parameter_is_a_group() {
    let out = new_folder("GroupPtrSame.cfg");
    let tla = fixture("GroupPtr.tla");
    let cfg = fixture("GroupPtrSame.cfg");
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--cfg",
        cfg.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stderr}");
    let text = std::fs::read_to_string(out.join("GroupPtr.tal")).unwrap();
    std::fs::remove_dir_all(&out).unwrap();
    assert!(text.contains("fair q_or_a\n"), "{text}");
}

fn judged(cfg: &str) -> Option<Vec<(String, String, Option<u64>)>> {
    let tla = fixture("FairArg.tla");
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
    if report["equal"] != true {
        return None;
    }
    super::trace_replay::replay(&tla, &cfg_path, &report);
    Some(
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
            .collect(),
    )
}

mod tool_tlc {
    use super::*;

    #[test]
    fn tool_tlc_fairness_on_a_state_argument_agrees_with_tlc() {
        if crate::support::skip_without(
            "Java/TLC",
            talia::trace::discover().is_ok(),
            "tool_tlc_fairness_on_a_state_argument_agrees_with_tlc",
        ) {
            return;
        }
        let expected = [
            (
                "FairArg.cfg",
                vec![("Returns", "holds", Some(36)), ("Gets", "violated", None)],
            ),
            ("FairArgNone.cfg", vec![("Returns", "violated", None)]),
            ("FairArgGuard.cfg", vec![("Returns", "violated", None)]),
            ("FairArgVacuous.cfg", vec![("Returns", "violated", None)]),
            (
                "FairArgNamed.cfg",
                vec![("Returns", "holds", Some(36)), ("Gets", "violated", None)],
            ),
            (
                "FairArgStrong.cfg",
                vec![("Returns", "holds", Some(36)), ("Gets", "violated", None)],
            ),
            (
                "FairArgStutter.cfg",
                vec![("Returns", "holds", Some(36)), ("Gets", "violated", None)],
            ),
        ];
        let mut faults = Vec::new();
        for (cfg, jobs) in expected {
            let Some(rows) = judged(cfg) else {
                faults.push(format!("{cfg}: the import differs from TLC"));
                continue;
            };
            for (index, (job, verdict, states)) in jobs.into_iter().enumerate() {
                let want = (job.to_string(), verdict.to_string(), states);
                if rows.get(index) != Some(&want) {
                    faults.push(format!("{cfg}: {want:?} expected, {rows:?}"));
                }
            }
        }
        assert!(faults.is_empty(), "{faults:#?}");
    }
}
