use super::*;

const KINDS: [&str; 3] = ["Case", "Div", "Ok"];

fn assert_each_equal(module: &str, uses: &[(&str, &[(&str, &str, Option<u64>)])]) {
    for kind in KINDS {
        for (name, rows) in uses {
            assert_equal(
                &format!("FnPoint{module}{kind}"),
                &format!("FnPoint{name}.cfg"),
                rows,
            );
        }
    }
}

const HOLDS: &[(&str, &str, Option<u64>)] = &[("Inv", "holds", Some(2))];

fn holds(name: &'static str) -> Vec<(&'static str, &'static str, Option<u64>)> {
    vec![(name, "holds", Some(2))]
}

fn violated(name: &'static str) -> Vec<(&'static str, &'static str, Option<u64>)> {
    vec![(name, "violated", None)]
}

fn assert_each_stops(module: &str, uses: &[(&str, Option<&str>, Vec<(&str, &str, Option<u64>)>)]) {
    for (name, detail, ok) in uses {
        for kind in ["Case", "Div"] {
            let spec = format!("FnPoint{module}{kind}");
            let report = judge(&spec, &format!("FnPoint{name}.cfg"));
            for row in report["rows"].as_array().unwrap() {
                assert_eq!(row["tlc"]["verdict"], "error", "{spec} {name}: {report:#}");
                assert_eq!(
                    row["native"]["verdict"], "error",
                    "{spec} {name}: {report:#}"
                );
                if let Some(detail) = detail {
                    let found = row["native"]["detail"].as_str().unwrap_or_default();
                    assert!(found.contains(detail), "{spec} {name}: {report:#}");
                }
            }
        }
        assert_equal(
            &format!("FnPoint{module}Ok"),
            &format!("FnPoint{name}.cfg"),
            ok,
        );
    }
}

#[test]
fn a_function_that_the_spec_only_applies_agrees_with_tlc() {
    if !tlc_available("a_function_that_the_spec_only_applies_agrees_with_tlc") {
        return;
    }
    let uses: Vec<(&str, Vec<(&str, &str, Option<u64>)>)> = vec![
        ("ApplyGood", holds("ApplyGood")),
        ("OpApply", holds("OpApply")),
        ("LetAlias", holds("LetAlias")),
        ("IfApply", holds("IfApply")),
        ("ExceptGood", holds("ExceptGood")),
        ("MakeFcn", holds("MakeFcn")),
        ("FnDef", holds("FnDef")),
        ("FnOfFn", holds("FnOfFn")),
    ];
    let uses: Vec<(&str, &[(&str, &str, Option<u64>)])> = uses
        .iter()
        .map(|(name, rows)| (*name, rows.as_slice()))
        .collect();
    assert_each_equal("", &uses);
}

#[test]
fn a_let_function_that_the_spec_only_applies_agrees_with_tlc() {
    if !tlc_available("a_let_function_that_the_spec_only_applies_agrees_with_tlc") {
        return;
    }
    let names = [
        "LetPlain",
        "LetAll",
        "LetEx",
        "LetFilter",
        "LetMap",
        "LetFnDef",
    ];
    let rows: Vec<Vec<(&str, &str, Option<u64>)>> = names.iter().map(|&name| holds(name)).collect();
    let uses: Vec<(&str, &[(&str, &str, Option<u64>)])> = names
        .iter()
        .zip(&rows)
        .map(|(name, rows)| (*name, rows.as_slice()))
        .collect();
    assert_each_equal("", &uses);
}

#[test]
fn an_application_in_each_cfg_place_agrees_with_tlc() {
    if !tlc_available("an_application_in_each_cfg_place_agrees_with_tlc") {
        return;
    }
    let type_ok = [("TypeOK", "holds", Some(2))];
    let property = [("TypeOK", "holds", Some(2)), ("Prop", "holds", Some(2))];
    let guarded = holds("EqGuarded");
    assert_each_equal(
        "",
        &[
            ("ViewApply", &type_ok[..]),
            ("Constraint", &type_ok[..]),
            ("ActConstraint", &type_ok[..]),
            ("Property", &property[..]),
            ("EqGuarded", &guarded[..]),
        ],
    );
    for module in ["Sym", "Mv", "Asm", "Inst"] {
        let cfg = if module == "Inst" {
            "InstApply"
        } else {
            module
        };
        let rows = if module == "Inst" {
            vec![("InstApply", "holds", Some(2))]
        } else {
            HOLDS.to_vec()
        };
        for kind in KINDS {
            assert_equal(
                &format!("FnPoint{module}{kind}"),
                &format!("FnPoint{cfg}.cfg"),
                &rows,
            );
        }
    }
}

#[test]
fn keys_of_each_shape_and_domain_agree_with_tlc() {
    if !tlc_available("keys_of_each_shape_and_domain_agree_with_tlc") {
        return;
    }
    let names = [
        "Args2",
        "TupleKey",
        "TupleTwo",
        "StrDom",
        "BigDom",
        "LatePoint",
    ];
    let rows: Vec<Vec<(&str, &str, Option<u64>)>> = names.iter().map(|&name| holds(name)).collect();
    let mut uses: Vec<(&str, &[(&str, &str, Option<u64>)])> = names
        .iter()
        .zip(&rows)
        .map(|(name, rows)| (*name, rows.as_slice()))
        .collect();
    let later = violated("LaterState");
    uses.push(("LaterState", &later[..]));
    assert_each_equal("", &uses);
    for kind in KINDS {
        assert_equal(
            &format!("FnPointLock{kind}"),
            "FnPointLockInv.cfg",
            &[("ReadInv", "holds", Some(4))],
        );
    }
}

#[test]
fn mixed_uses_agree_with_tlc() {
    if !tlc_available("mixed_uses_agree_with_tlc") {
        return;
    }
    let only = violated("OnlyOne");
    let after = violated("MixInvAfter");
    let two = holds("TwoLevel");
    assert_each_equal(
        "",
        &[
            ("MixNextLater", &only[..]),
            ("MixInvAfter", &after[..]),
            ("MixNextFirstInitV", &only[..]),
            ("TwoLevel", &two[..]),
        ],
    );
    for kind in KINDS {
        assert_equal(
            &format!("FnPointAsmGuard{kind}"),
            "FnPointAsmGuard.cfg",
            HOLDS,
        );
    }
    assert_equal(
        "FnPointOk",
        "FnPointTwoInv.cfg",
        &[("TwoInvA", "violated", None), ("TwoInvB", "holds", Some(2))],
    );
    for kind in ["Case", "Div"] {
        let report = judge(&format!("FnPoint{kind}"), "FnPointTwoInv.cfg");
        let verdicts: Vec<(String, String)> = tlc_rows(&report)
            .into_iter()
            .map(|(job, verdict, _)| (job, verdict))
            .collect();
        let expected = [("TwoInvA", "violated"), ("TwoInvB", "error")]
            .map(|(job, verdict)| (job.to_string(), verdict.to_string()));
        assert_eq!(verdicts, expected, "{report:#}");
        for row in report["rows"].as_array().unwrap() {
            let violated = row["job"] == "TwoInvA";
            let verdict = if violated { "violated" } else { "error" };
            assert_eq!(row["native"]["verdict"], verdict, "{report:#}");
            assert_eq!(row["equal"], violated, "{report:#}");
            assert_eq!(row["judged"], violated, "{report:#}");
        }
        assert_eq!(report["equal"], false, "{report:#}");
        assert_eq!(report["judged"], false, "{report:#}");
    }
}

#[test]
fn a_key_outside_the_domain_stops_as_tlc_does() {
    if !tlc_available("a_key_outside_the_domain_stops_as_tlc_does") {
        return;
    }
    for (cfg, stop) in [
        ("OutKey", "_at' violates requires"),
        ("OutKeyState", "the key is not in the DOMAIN of f"),
    ] {
        for kind in ["Case", "Div", "Ok"] {
            let spec = format!("FnPoint{kind}");
            let report = judge(&spec, &format!("FnPoint{cfg}.cfg"));
            let row = &report["rows"][0];
            assert_eq!(row["tlc"]["verdict"], "error", "{report:#}");
            assert_eq!(row["native"]["verdict"], "error", "{report:#}");
            let detail = row["native"]["detail"].as_str().unwrap_or_default();
            let expected = if kind == "Ok" {
                "map lookup key is absent"
            } else {
                stop
            };
            assert!(detail.contains(expected), "{report:#}");
        }
    }
}

#[test]
fn a_function_read_as_a_whole_value_keeps_the_map() {
    if !tlc_available("a_function_read_as_a_whole_value_keeps_the_map") {
        return;
    }
    assert_each_stops(
        "",
        &[
            ("Domain", None, holds("Domain")),
            ("ExceptBad", None, holds("ExceptBad")),
            ("EqDiff", None, holds("EqDiff")),
            ("Combine", None, holds("Combine")),
            ("ViewWhole", None, vec![("TypeOK", "holds", Some(2))]),
            ("StoreNext", None, holds("StoreRead")),
            ("MixInitFirst", None, holds("ApplyGood")),
            ("MixInitLater", None, holds("ApplyGood")),
            ("MixNextFirst", None, violated("OnlyOne")),
            ("MixInvFirst", None, holds("MixInvFirst")),
        ],
    );
    assert_each_stops("AsmIn", &[("AsmIn", None, HOLDS.to_vec())]);
    assert_each_stops("Cfg", &[("Cfg", None, HOLDS.to_vec())]);
    assert_each_equal(
        "",
        &[
            ("OpIgnore", &holds("OpIgnore")[..]),
            ("StoreGuarded", &holds("StoreRead")[..]),
        ],
    );
}

#[test]
fn the_instanced_lock_form_is_imported_and_its_refinement_stops_on_both() {
    if !tlc_available("the_instanced_lock_form_is_imported_and_its_refinement_stops_on_both") {
        return;
    }
    for (cfg, property) in [("LockBoth", "Refines"), ("LockFirst", "RefinesFirst")] {
        for kind in ["Case", "Div"] {
            let report = judge(&format!("FnPointLock{kind}"), &format!("FnPoint{cfg}.cfg"));
            let row = report["rows"]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| row["job"] == property)
                .unwrap_or_else(|| panic!("{report:#}"));
            assert_eq!(row["tlc"]["verdict"], "error", "{report:#}");
            assert_eq!(row["native"]["verdict"], "error", "{report:#}");
            assert_eq!(row["equal"], false, "{report:#}");
            assert_eq!(row["judged"], false, "{report:#}");
            let invariant = report["rows"]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| row["job"] == "ReadInv")
                .unwrap();
            for side in ["tlc", "native"] {
                assert_eq!(invariant[side]["verdict"], "holds", "{report:#}");
                assert_eq!(invariant[side]["states"], 4, "{report:#}");
            }
            assert_eq!(invariant["equal"], true, "{report:#}");
            assert_eq!(invariant["judged"], true, "{report:#}");
        }
        assert_equal(
            "FnPointLockOk",
            &format!("FnPoint{cfg}.cfg"),
            &[("ReadInv", "holds", Some(4)), (property, "holds", Some(4))],
        );
    }
}

#[test]
fn an_instanced_comparison_keeps_its_invariant_isolated() {
    if !tlc_available("an_instanced_comparison_keeps_its_invariant_isolated") {
        return;
    }
    for kind in ["Case", "Div"] {
        let report = judge(&format!("FnPointInst{kind}"), "FnPointInstCompare.cfg");
        assert_eq!(report["equal"], false, "{report:#}");
        assert_eq!(report["judged"], false, "{report:#}");
        let rows = report["rows"].as_array().unwrap();
        assert_eq!(rows.len(), 2, "{report:#}");
        for row in rows {
            let invariant = row["job"] == "Inv";
            assert!(invariant || row["job"] == "Refines", "{report:#}");
            let verdict = if invariant { "holds" } else { "error" };
            for side in ["tlc", "native"] {
                assert_eq!(row[side]["verdict"], verdict, "{report:#}");
                if invariant {
                    assert_eq!(row[side]["states"], 2, "{report:#}");
                }
            }
            assert_eq!(row["equal"], invariant, "{report:#}");
            assert_eq!(row["judged"], invariant, "{report:#}");
        }
    }
    assert_equal(
        "FnPointInstOk",
        "FnPointInstCompare.cfg",
        &[("Inv", "holds", Some(2)), ("Refines", "holds", Some(2))],
    );
}

#[test]
fn a_function_defined_by_choose_agrees_with_tlc() {
    if !tlc_available("a_function_defined_by_choose_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "FnChoose",
        "FnChooseGood.cfg",
        &[("Good", "holds", Some(2))],
    );
    assert_equal("FnChoose", "FnChooseDiv.cfg", &[("Div", "holds", Some(2))]);
    let report = judge("FnChoose", "FnChooseBad.cfg");
    let row = &report["rows"][0];
    assert_eq!(row["tlc"]["verdict"], "error", "{report:#}");
    assert_eq!(row["native"]["verdict"], "error", "{report:#}");
    let detail = row["native"]["detail"].as_str().unwrap_or_default();
    assert!(
        detail.contains("pick has no element to choose"),
        "{report:#}"
    );
}

#[test]
fn the_map_of_a_function_defined_by_choose_has_a_switch() {
    let tla = fixture("FnChoose.tla");
    let cfg = fixture("FnChooseGood.cfg");
    for (label, switch, form) in [
        ("on", &[][..], true),
        ("off", &["--disable-opt", "tla-choose-points"][..], false),
    ] {
        let out = new_folder(&format!("choose-points-{label}"));
        let mut args = vec![
            "import",
            tla.to_str().unwrap(),
            "--cfg",
            cfg.to_str().unwrap(),
        ];
        args.extend(["--out", out.to_str().unwrap()]);
        args.extend(switch);
        let output = talia(&args);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let text = std::fs::read_to_string(out.join("FnChoose.tal")).unwrap();
        assert_eq!(text.contains("const g_at_ok:"), form, "{text}");
        assert_eq!(text.contains("const gs_at_ok:"), form, "{text}");
        assert!(
            text.contains("fn g_at(") && !text.contains("gd_at_ok"),
            "{text}"
        );
        std::fs::remove_dir_all(&out).unwrap();
    }
}
