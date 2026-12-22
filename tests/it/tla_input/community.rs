use super::*;

fn tlc_available(test: &str) -> bool {
    !crate::support::skip_without("Java/TLC", talia::trace::discover().is_ok(), test)
}

fn judge(spec: &str, cfg: &str) -> serde_json::Value {
    let tla = fixture(&format!("{spec}.tla"));
    let cfg = fixture(cfg);
    let output = talia(&[
        "check",
        tla.to_str().unwrap(),
        "--cfg",
        cfg.to_str().unwrap(),
        "--engine",
        "parity",
        "--json",
        "--workers",
        "1",
        "--timeout",
        "120",
    ]);
    let report = serde_json::from_slice(&output.stdout).unwrap_or_else(|error| {
        panic!(
            "{spec}: {error}: {}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )
    });
    super::trace_replay::replay(&tla, &cfg, &report);
    report
}

fn rows(report: &serde_json::Value) -> Vec<(String, String, Option<u64>)> {
    report["rows"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            assert_eq!(
                row["tlc"]["verdict"], row["native"]["verdict"],
                "{report:#}"
            );
            (
                row["job"].as_str().unwrap().to_string(),
                row["tlc"]["verdict"].as_str().unwrap().to_string(),
                row["tlc"]["states"].as_u64(),
            )
        })
        .collect()
}

fn owned(expected: &[(&str, &str, Option<u64>)]) -> Vec<(String, String, Option<u64>)> {
    expected
        .iter()
        .map(|(job, verdict, states)| (job.to_string(), verdict.to_string(), *states))
        .collect()
}

fn native_jobs(cfg: &str, switch: &[&str]) -> Vec<(String, String, Option<u64>)> {
    let tla = fixture("CommSeq.tla");
    let cfg = fixture(cfg);
    let mut args = vec![
        "check",
        tla.to_str().unwrap(),
        "--cfg",
        cfg.to_str().unwrap(),
        "--json",
        "--workers",
        "1",
    ];
    args.extend(switch);
    let output = talia(&args);
    let report: serde_json::Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", String::from_utf8_lossy(&output.stderr)));
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| {
            (
                job["property"].as_str().unwrap().to_string(),
                job["actual"].as_str().unwrap().to_string(),
                job["states"].as_u64(),
            )
        })
        .collect()
}

#[test]
fn community_table_and_text_paths_give_the_same_verdicts_and_states() {
    let off = ["--disable-opt", "tla-community-table"];
    let text = native_jobs("CommSeqPaths.cfg", &off);
    assert_eq!(native_jobs("CommSeqPaths.cfg", &[]), text);
    assert!(
        text.iter()
            .any(|(job, _, states)| job == "prefix" && *states == Some(15)),
        "{text:?}"
    );
    for cfg in [
        "CommSeqFar.cfg",
        "CommSeqBelow.cfg",
        "CommSeqMax.cfg",
        "CommSeqMin.cfg",
    ] {
        let (table, text) = (native_jobs(cfg, &[]), native_jobs(cfg, &off));
        assert_eq!(table, text, "{cfg}");
        assert!(
            text.iter().all(|(_, actual, _)| actual == "ToolError"),
            "{cfg}: {text:?}"
        );
    }
    let tla = fixture("CommSeq.tla");
    for (label, switch, form) in [("on", &[][..], true), ("off", &off[..], false)] {
        let out = new_folder(&format!("table-{label}"));
        let mut args = vec!["import", tla.to_str().unwrap(), "--cfg"];
        let cfg = fixture("CommSeqPaths.cfg");
        args.push(cfg.to_str().unwrap());
        args.extend(["--out", out.to_str().unwrap()]);
        args.extend(switch);
        let output = talia(&args);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let text = std::fs::read_to_string(out.join("CommSeq.tal")).unwrap();
        assert_eq!(text.contains("set.max("), form, "{text}");
        assert_eq!(text.contains("set.min("), form, "{text}");
        assert!(text.contains("list.is_prefix("), "{text}");
        std::fs::remove_dir_all(&out).unwrap();
    }
}

#[test]
fn the_switch_of_the_table_applies_only_to_a_tla_entry() {
    let tal = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/stuttering.tal");
    let output = talia(&[
        "check",
        tal.to_str().unwrap(),
        "--disable-opt",
        "tla-community-table",
    ]);
    assert_eq!(output.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("applies only to a .tla entry"),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn a_java_only_module_a_symmetric_member_and_an_instance_subscript_are_refused() {
    assert_refused(
        "RefuseTlcExt",
        &format!("{}:2:19", fixture("RefuseTlcExt.tla").display()),
        "EXTENDS TLCExt: the module exists only as Java code in TLC (census V3)",
    );
    assert_refused(
        "RefuseSymMember",
        &format!("{}:6:17", fixture("RefuseSymMember.tla").display()),
        "a model value of a SYMMETRY set named in the model",
    );
    assert_refused(
        "RefuseInstSub",
        &format!("{}:7:17", fixture("RefuseInstSub.tla").display()),
        "[A]_I!v in an action: TLC 1.7.4 and the pinned 1.8 build stop with an error on this form; nothing judges the import",
    );
}

#[test]
fn a_symmetric_member_that_the_import_writes_as_a_filler_is_refused() {
    assert_refused(
        "RefuseSymFiller",
        &format!("{}:9:31", fixture("RefuseSymFiller.tla").display()),
        "a value of a type with a SYMMETRY set that the import must fill with a fixed value",
    );
}

fn jobs_of(tla: &str, cfg: &str, switch: &[&str]) -> Vec<(String, String, Option<u64>)> {
    let (tla, cfg) = (fixture(tla), fixture(cfg));
    let mut args = vec![
        "check",
        tla.to_str().unwrap(),
        "--cfg",
        cfg.to_str().unwrap(),
    ];
    args.extend(["--json", "--workers", "1"]);
    args.extend(switch);
    let output = talia(&args);
    let report: serde_json::Value = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", String::from_utf8_lossy(&output.stderr)));
    report["jobs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|job| {
            (
                job["property"].as_str().unwrap().to_string(),
                job["actual"].as_str().unwrap().to_string(),
                job["states"].as_u64(),
            )
        })
        .collect()
}

#[test]
fn a_fold_with_plus_takes_the_native_form() {
    let tla = fixture("CommSum.tla");
    let cfg = fixture("CommSum.cfg");
    let out = new_folder("fold-plus");
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--cfg",
        cfg.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = std::fs::read_to_string(out.join("CommSum.tal")).unwrap();
    assert!(text.contains("map.sum_on("), "{text}");
    std::fs::remove_dir_all(&out).unwrap();
}

#[test]
fn a_folder_module_with_the_shipped_tree_keeps_the_native_form() {
    let import = |folder: &str, spec: &str| {
        let out = new_folder(&format!("c9-{spec}"));
        let tla = fixture(&format!("{folder}/{spec}.tla"));
        let output = talia(&[
            "import",
            tla.to_str().unwrap(),
            "--out",
            out.to_str().unwrap(),
        ]);
        let text = std::fs::read_to_string(out.join(format!("{spec}.tal"))).unwrap_or_default();
        let _ = std::fs::remove_dir_all(&out);
        (
            output.status.code(),
            text,
            String::from_utf8_lossy(&output.stderr).into_owned(),
        )
    };
    let (code, text, stderr) = import("foldtree", "FoldTree");
    assert_eq!(code, Some(0), "{stderr}");
    assert!(text.contains("map.sum_on("), "{text}");
    let import_lines = crate::support::without_gate(&stderr);
    assert!(!import_lines.contains("warning:"), "{stderr}");
    for line in [
        "module Folds: read from the file",
        "module Functions: read from ",
        "operator SumFunctionOnSet: the native form of the table",
    ] {
        assert!(stderr.contains(line), "{line:?} not in\n{stderr}");
    }
    let (code, _, stderr) = import("foldchanged", "FoldChanged");
    assert_eq!(code, Some(2), "{stderr}");
    assert!(
        stderr.contains("foldchanged/Folds.tla:1: this file holds the module \"Folds\"")
            && stderr.contains("Talia has a native form for SumFunctionOnSet of \"Functions\""),
        "{stderr}"
    );
}

mod tool_tlc {
    use super::*;

    #[test]
    fn community_table_rows_agree_with_tlc() {
        if !tlc_available("community_table_rows_agree_with_tlc") {
            return;
        }
        let report = judge("CommSeq", "CommSeq.cfg");
        assert_eq!(report["equal"], true, "{report:#}");
        assert_eq!(
            rows(&report),
            owned(&[
                ("Prefix", "holds", Some(15)),
                ("Removal", "holds", Some(15)),
                ("Sets", "holds", Some(15)),
                ("Bounded", "holds", Some(15)),
                ("Common", "holds", Some(15)),
                ("Short", "violated", None),
                ("deadlock", "deadlock", None),
            ])
        );
        let report = judge("CommSum", "CommSum.cfg");
        assert_eq!(report["equal"], true, "{report:#}");
        assert_eq!(
            rows(&report),
            owned(&[
                ("Inv", "holds", Some(9)),
                ("Bounded", "holds", Some(9)),
                ("Small", "violated", None),
                ("deadlock", "deadlock", None),
            ])
        );
    }

    #[test]
    fn community_sum_diagnostics_stop_where_tlc_stops() {
        if !tlc_available("community_sum_diagnostics_stop_where_tlc_stops") {
            return;
        }
        for (cfg, job, diagnostic) in [
            (
                "CommSumErrorsMissing.cfg",
                "Missing",
                "map lookup key is absent",
            ),
            ("CommSumErrorsSum.cfg", "SumOverflow", "64-bit range"),
            ("CommSumErrorsSumOn.cfg", "SumOnOverflow", "64-bit range"),
            ("CommSumErrorsFold.cfg", "FoldOverflow", "64-bit range"),
            ("CommSumErrorsFoldOn.cfg", "FoldOnOverflow", "64-bit range"),
        ] {
            let report = judge("CommSumErrors", cfg);
            assert_eq!(rows(&report), owned(&[(job, "error", None)]), "{cfg}");
            let row = &report["rows"][0];
            assert_eq!(row["different"], false, "{report:#}");
            assert_eq!(row["why"], "both tools stopped with an error", "{report:#}");
            let detail = row["native"]["detail"].as_str().unwrap();
            assert!(detail.contains(diagnostic), "{report:#}");
        }
    }

    #[test]
    fn a_module_of_the_spec_folder_wins_over_the_table() {
        let off = ["--disable-opt", "tla-community-table"];
        for switch in [&[][..], &off[..]] {
            let own = jobs_of("ownmax/OwnMax.tla", "ownmax/OwnMax.cfg", switch);
            assert_eq!(
                own,
                owned(&[
                    ("<structural>", "Holds", Some(2)),
                    ("inv", "Holds", Some(2))
                ]),
                "{switch:?}"
            );
            let shipped = jobs_of("OwnMaxShipped.tla", "OwnMaxShipped.cfg", switch);
            assert_eq!(
                shipped,
                owned(&[
                    ("<structural>", "Holds", Some(2)),
                    ("inv", "Counterexample", Some(2))
                ]),
                "{switch:?}"
            );
        }
        if !tlc_available("a_module_of_the_spec_folder_wins_over_the_table") {
            return;
        }
        let report = judge("ownmax/OwnMax", "ownmax/OwnMax.cfg");
        assert_eq!(report["equal"], true, "{report:#}");
        assert_eq!(rows(&report), owned(&[("Inv", "holds", Some(2))]));
    }

    #[test]
    fn community_table_rows_stop_where_tlc_stops() {
        if !tlc_available("community_table_rows_stop_where_tlc_stops") {
            return;
        }
        for (spec, cfg, job) in [
            ("CommSeq", "CommSeqFar.cfg", "RemoveFar"),
            ("CommSeq", "CommSeqBelow.cfg", "RemoveBelow"),
            ("CommSeq", "CommSeqMax.cfg", "MaxEmpty"),
            ("CommSeq", "CommSeqMin.cfg", "MinEmpty"),
            ("CommSeq", "CommSeqCommon.cfg", "CommonEmpty"),
            ("CommSum", "CommSumStop.cfg", "Outside"),
        ] {
            let report = judge(spec, cfg);
            assert_eq!(rows(&report), owned(&[(job, "error", None)]), "{cfg}");
        }
    }
}
