use super::forms15::refused;
use super::*;

fn rows(
    job: &'static str,
    verdict: &'static str,
    states: u64,
) -> Vec<(&'static str, &'static str, Option<u64>)> {
    let found = (verdict == "holds").then_some(states);
    vec![(job, verdict, found), ("deadlock", "holds", Some(states))]
}

fn both_stop(spec: &str, cfg: &str, job: &str) {
    let report = judge(spec, cfg);
    let row = report["rows"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["job"] == job)
        .unwrap_or_else(|| panic!("no job {job}: {report:#}"));
    assert_eq!(row["tlc"]["verdict"], "error", "{report:#}");
    assert_eq!(row["native"]["verdict"], "error", "{report:#}");
}

#[test]
fn instance_with_parameters_agrees_with_tlc() {
    if !tlc_available("instance_with_parameters_agrees_with_tlc") {
        return;
    }
    let spec = "instparam/ParamInst";
    assert_equal(
        spec,
        "instparam/ParamInstGood.cfg",
        &[
            ("InvGood", "holds", Some(3)),
            ("InvPer", "holds", Some(3)),
            ("InvBounded", "holds", Some(3)),
            ("deadlock", "holds", Some(3)),
        ],
    );
    assert_equal(
        spec,
        "instparam/ParamInstBad.cfg",
        &rows("InvBad", "violated", 3),
    );
    assert_equal(
        spec,
        "instparam/ParamInstTwo.cfg",
        &rows("InvBounded", "violated", 3),
    );
    both_stop(spec, "instparam/ParamInstStop.cfg", "InvStop");
    assert_equal(
        spec,
        "instparam/ParamInstCap.cfg",
        &rows("InvCap", "violated", 3),
    );
    assert_equal(
        spec,
        "instparam/ParamInstCapLet.cfg",
        &rows("InvCapLet", "violated", 3),
    );
    assert_equal(
        spec,
        "instparam/ParamInstCapSome.cfg",
        &rows("InvCapSome", "holds", 3),
    );
}

#[test]
fn instance_with_parameters_neighbours_are_refused() {
    refused(
        "instparam/ParamVar",
        "instparam/ParamVar.cfg",
        "ParamVar.tla:10:14",
        "an argument of an INSTANCE with parameters that is not a CONSTANT or a name bound in a set that reads no VARIABLE (census INST4)",
    );
    refused(
        "instparam/ParamRec",
        "instparam/ParamRec.cfg",
        "ParamRecLib.tla:6:1",
        "a function definition, RECURSIVE definition or LET function of a module instanced with parameters that reads a parameter (census INST4)",
    );
    let inst4 =
        "a name through an INSTANCE with parameters or of a standard module (M!Op; census INST4)";
    refused(
        "instparam/ParamWith",
        "instparam/ParamWith.cfg",
        "ParamWith.tla:10:25",
        inst4,
    );
    refused(
        "instparam/ParamOpArg",
        "instparam/ParamOpArg.cfg",
        "ParamOpArg.tla:10:25",
        inst4,
    );
}

#[test]
fn tuple_domain_quantifiers_agree_with_tlc() {
    if !tlc_available("tuple_domain_quantifiers_agree_with_tlc") {
        return;
    }
    let spec = "tupdom/TupDom";
    assert_equal(spec, "tupdom/TupDomAll.cfg", &rows("InvAll", "holds", 2));
    assert_equal(
        spec,
        "tupdom/TupDomLast.cfg",
        &rows("InvLast", "violated", 2),
    );
    assert_equal(spec, "tupdom/TupDomAny.cfg", &rows("InvAny", "holds", 2));
    assert_equal(
        spec,
        "tupdom/TupDomNone.cfg",
        &rows("InvNone", "violated", 2),
    );
    assert_equal(
        spec,
        "tupdom/TupDomArith.cfg",
        &rows("InvArith", "holds", 2),
    );
    both_stop("tupdom/TupDomStop", "tupdom/TupDomStop.cfg", "Inv");
    assert_equal(
        "tupdom/TupDomAssume",
        "tupdom/TupDomAssume.cfg",
        &[("assumptions", "holds", None)],
    );
    assert_equal(
        "tupdom/TupDomAssume",
        "tupdom/TupDomAssumeFalse.cfg",
        &[("assumptions", "violated", None)],
    );
}

#[test]
fn a_bound_name_hides_the_tuple_definition() {
    if !tlc_available("a_bound_name_hides_the_tuple_definition") {
        return;
    }
    let violated = |job: &'static str| rows(job, "violated", 1);
    assert_equal("tupdom/TupHide", "tupdom/TupHide.cfg", &violated("Inv"));
    assert_equal(
        "tupdom/TupHideExt",
        "tupdom/TupHideExt.cfg",
        &violated("Inv"),
    );
    let spec = "tupdom/TupHideHere";
    assert_equal(spec, "tupdom/TupHideHereParam.cfg", &violated("InvParam"));
    assert_equal(spec, "tupdom/TupHideHereFn.cfg", &violated("InvFn"));
    assert_equal(spec, "tupdom/TupHideHereLet.cfg", &violated("InvLet"));
    assert_equal(
        spec,
        "tupdom/TupHideHereRoot.cfg",
        &rows("InvRoot", "holds", 1),
    );
}

#[test]
fn tuple_domain_named_by_the_cfg_keeps_its_refusal() {
    refused(
        "tupdom/TupDomCfg",
        "tupdom/TupDomCfg.cfg",
        "TupDomCfg.tla:9:28",
        "a tuple read at a computed position (census TY5)",
    );
}
