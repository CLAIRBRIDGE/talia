use super::*;

mod census_act;
mod census_cfg;
mod census_ch;
mod census_con;
mod census_ctl;
mod census_inst;
mod census_mod;
mod census_op;
mod census_refused;
mod census_seq;
mod census_set;
mod census_tmp;
mod census_x;
mod cfg_replace;
mod choose_order;
mod closure;
mod closure_mutation;
mod closure_round4;
mod fair_guard;
mod fn_points;
mod forms15;
mod general;
mod group_sub;
mod inst_param;
mod key_rules;
mod let_fn;
mod modscope;
mod mutation;
#[cfg(feature = "test-hooks")]
mod mv_order;
mod opt_flow;
mod precedence;
mod prop_fair;
mod rules;
mod seq_index;
mod short_circuit;
mod stop_proof;
mod subact;
mod sum_nil;
mod sum_tag_proof;
mod symtriv;
mod tlcget;
mod unit22;
mod unit22_round10;
mod unit22_round2;
mod unit22_round3;
mod unit22_round4;
mod unit22_round6;
mod unit22_round8;
mod unit22_round9;
mod unset_path;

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

fn tlc_rows(report: &serde_json::Value) -> Vec<(String, String, Option<u64>)> {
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

fn assert_equal(spec: &str, cfg: &str, expected: &[(&str, &str, Option<u64>)]) {
    let report = judge(spec, cfg);
    assert_eq!(report["equal"], true, "{spec} with {cfg}: {report:#}");
    let expected: Vec<(String, String, Option<u64>)> = expected
        .iter()
        .map(|(job, verdict, states)| (job.to_string(), verdict.to_string(), *states))
        .collect();
    assert_eq!(tlc_rows(&report), expected, "{report:#}");
}

#[test]
fn subseq_agrees_with_tlc() {
    if !tlc_available("subseq_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "SubSeq",
        "SubSeq.cfg",
        &[
            ("DropKeeps", "holds", Some(15)),
            ("Rest", "holds", Some(15)),
            ("Empty", "holds", Some(15)),
            ("NoTwoTwo", "violated", None),
            ("deadlock", "deadlock", None),
        ],
    );
}

#[test]
fn subexpression_references_agree_with_tlc() {
    if !tlc_available("subexpression_references_agree_with_tlc") {
        return;
    }
    assert_equal(
        "SubExpr",
        "SubExpr.cfg",
        &[
            ("Inv1", "holds", Some(4)),
            ("Inv2", "holds", Some(4)),
            ("Inv3", "violated", None),
            ("deadlock", "holds", Some(4)),
        ],
    );
}

#[test]
fn recursive_function_definitions_agree_with_tlc() {
    if !tlc_available("recursive_function_definitions_agree_with_tlc") {
        return;
    }
    assert_equal(
        "RecFun",
        "RecFun.cfg",
        &[
            ("SumBound", "holds", Some(40)),
            ("MaxIsMax", "holds", Some(40)),
            ("Perms", "holds", Some(40)),
            ("SumSmall", "violated", None),
            ("deadlock", "deadlock", None),
        ],
    );
}

#[test]
fn operator_parameters_of_an_instance_agree_with_tlc() {
    if !tlc_available("operator_parameters_of_an_instance_agree_with_tlc") {
        return;
    }
    assert_equal(
        "OpParam",
        "OpParam.cfg",
        &[
            ("Small", "holds", Some(5)),
            ("Plus", "holds", Some(5)),
            ("Shift", "holds", Some(5)),
            ("Big", "violated", None),
            ("deadlock", "holds", Some(5)),
        ],
    );
}

#[test]
fn primed_arguments_print_and_theorem_names_agree_with_tlc() {
    if !tlc_available("primed_arguments_print_and_theorem_names_agree_with_tlc") {
        return;
    }
    assert_equal(
        "PrimeArg",
        "PrimeArg.cfg",
        &[
            ("Inv", "holds", Some(4)),
            ("Logged", "holds", Some(4)),
            ("Small", "violated", None),
            ("deadlock", "deadlock", None),
        ],
    );
}

#[test]
fn local_names_stay_in_their_module_as_tlc_says() {
    if !tlc_available("local_names_stay_in_their_module_as_tlc_says") {
        return;
    }
    assert_equal("LocalScope", "LocalScope.cfg", &[("Inv", "holds", Some(9))]);
}

fn assert_both_stop(spec: &str, cfg: &str, jobs: &[&str]) {
    let report = judge(spec, cfg);
    assert_eq!(report["judged"], false, "{report:#}");
    let rows = report["rows"].as_array().unwrap();
    let named: Vec<&serde_json::Value> = rows
        .iter()
        .filter(|row| jobs.iter().any(|job| row["job"] == *job))
        .collect();
    assert_eq!(named.len(), jobs.len(), "{report:#}");
    for row in rows
        .iter()
        .filter(|row| !jobs.iter().any(|job| row["job"] == *job))
    {
        assert_eq!(row["equal"], true, "{spec} with {cfg}: {report:#}");
    }
    for row in named {
        assert_eq!(
            row["tlc"]["verdict"], "error",
            "{spec} with {cfg}: {report:#}"
        );
        assert_eq!(
            row["native"]["verdict"], "error",
            "{spec} with {cfg}: {report:#}"
        );
        let detail = row["native"]["detail"].as_str().unwrap_or_default();
        assert!(
            detail.contains("reached unreachable") && detail.contains(&format!("{spec}.tla:")),
            "{spec} with {cfg}: {report:#}"
        );
    }
}

#[test]
fn places_where_tlc_stops_agree_with_tlc() {
    if !tlc_available("places_where_tlc_stops_agree_with_tlc") {
        return;
    }
    for spec in ["CaseAct", "CaseExpr"] {
        assert_equal(
            spec,
            &format!("{spec}.cfg"),
            &[("Inv", "holds", Some(3)), ("deadlock", "holds", Some(3))],
        );
        assert_both_stop(spec, &format!("{spec}Stop.cfg"), &["Inv", "deadlock"]);
    }
    assert_equal(
        "FieldRead",
        "FieldRead.cfg",
        &[
            ("Written", "holds", Some(6)),
            ("deadlock", "holds", Some(6)),
        ],
    );
    assert_both_stop("FieldRead", "FieldReadStop.cfg", &["Valued"]);
}

#[test]
fn an_option_from_an_annotation_agrees_with_tlc() {
    if !tlc_available("an_option_from_an_annotation_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "OptVal",
        "OptVal.cfg",
        &[
            ("Seen", "holds", Some(4)),
            ("Fresh", "holds", Some(4)),
            ("Member", "holds", Some(4)),
            ("Behind", "holds", Some(4)),
            ("Small", "violated", None),
            ("deadlock", "deadlock", None),
        ],
    );
}

#[test]
fn the_checked_unwrap_of_an_option_agrees_with_tlc() {
    if !tlc_available("the_checked_unwrap_of_an_option_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "OptRead",
        "OptRead.cfg",
        &[("Pos", "holds", Some(4)), ("deadlock", "holds", Some(4))],
    );
    assert_both_stop("OptRead", "OptReadStop.cfg", &["Bad"]);
}

#[test]
fn option_values_in_a_function_and_their_checked_reads_agree_with_tlc() {
    if !tlc_available("option_values_in_a_function_and_their_checked_reads_agree_with_tlc") {
        return;
    }
    assert_equal(
        "OptMap",
        "OptMap.cfg",
        &[
            ("Ok", "holds", Some(9)),
            ("Grows", "holds", Some(9)),
            ("InSeen", "holds", Some(9)),
            ("Small", "violated", None),
            ("deadlock", "holds", Some(9)),
        ],
    );
    assert_both_stop("OptMap", "OptMapStopSet.cfg", &["BadSet"]);
    assert_both_stop("OptMap", "OptMapStopFn.cfg", &["BadFn"]);
    assert_both_stop("OptMap", "OptMapStopRec.cfg", &["BadRec"]);
}

#[test]
fn a_declared_record_type_that_no_value_builds_agrees_with_tlc() {
    if !tlc_available("a_declared_record_type_that_no_value_builds_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "OptRecNone",
        "OptRecNone.cfg",
        &[
            ("Empty", "holds", Some(2)),
            ("Small", "holds", Some(2)),
            ("deadlock", "holds", Some(2)),
        ],
    );
}

#[test]
fn an_operator_argument_that_tlc_does_not_read_agrees_with_tlc() {
    if !tlc_available("an_operator_argument_that_tlc_does_not_read_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "ArgStop",
        "ArgStop.cfg",
        &[
            ("Ok", "holds", Some(3)),
            ("Ok2", "holds", Some(3)),
            ("deadlock", "holds", Some(3)),
        ],
    );
}

#[test]
fn rule_tr1_agrees_with_tlc() {
    if !tlc_available("rule_tr1_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "Tr1",
        "Tr1.cfg",
        &[
            ("TypeOK", "holds", Some(7)),
            ("Inv", "holds", Some(7)),
            ("Set", "holds", Some(7)),
            ("Never", "violated", None),
            ("KeyRead", "holds", Some(7)),
            ("KeyExcept", "holds", Some(7)),
            ("deadlock", "holds", Some(7)),
        ],
    );
    assert_both_stop("Tr1", "Tr1Stop.cfg", &["BadKey"]);
}

#[test]
fn a_sum_type_by_kind_agrees_with_tlc() {
    if !tlc_available("a_sum_type_by_kind_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "SumKind",
        "SumKind.cfg",
        &[
            ("Placed", "holds", Some(5)),
            ("NotTwo", "violated", None),
            ("Low", "holds", Some(5)),
            ("deadlock", "holds", Some(5)),
        ],
    );
    assert_both_stop("SumKind", "SumKindStop.cfg", &["Bad"]);
}

#[test]
fn a_sum_type_by_tag_agrees_with_tlc() {
    if !tlc_available("a_sum_type_by_tag_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "SumTag",
        "SumTag.cfg",
        &[
            ("Low", "holds", Some(7)),
            ("NotOne", "violated", None),
            ("deadlock", "deadlock", None),
        ],
    );
    assert_both_stop("SumTag", "SumTagStop.cfg", &["Bad"]);
}

#[test]
fn a_sum_type_by_fields_agrees_with_tlc() {
    if !tlc_available("a_sum_type_by_fields_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "SumFields",
        "SumFields.cfg",
        &[
            ("Small", "holds", Some(4)),
            ("NotAck", "violated", None),
            ("deadlock", "deadlock", None),
        ],
    );
    assert_both_stop("SumFields", "SumFieldsStop.cfg", &["Bad"]);
}

#[test]
fn a_false_invariant_that_reads_no_variable_agrees_with_tlc() {
    if !tlc_available("a_false_invariant_that_reads_no_variable_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "ConstInv",
        "ConstInv.cfg",
        &[
            ("Never", "violated", None),
            ("Small", "holds", Some(2)),
            ("deadlock", "holds", Some(2)),
        ],
    );
}
