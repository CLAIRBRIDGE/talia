use super::*;

const ORDER: &str = "not supported by talia import yet: \\A or \\E over values whose order in TLC is not their order in Talia";

fn rows(
    job: &'static str,
    verdict: &'static str,
) -> Vec<(&'static str, &'static str, Option<u64>)> {
    let found = (verdict == "holds").then_some(2);
    vec![(job, verdict, found), ("deadlock", "holds", Some(2))]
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

fn refused_order(spec: &str, cfg: &str, place: &str) {
    let out = new_folder(&format!("{spec}-{cfg}").replace('/', "-"));
    let (tla, cfg) = (fixture(&format!("{spec}.tla")), fixture(cfg));
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--cfg",
        cfg.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{stderr}");
    assert!(
        stderr.contains(&format!("{place}: {ORDER}")),
        "{place}: {stderr}"
    );
}

#[test]
fn function_parameter_keys_agree_with_tlc() {
    if !tlc_available("function_parameter_keys_agree_with_tlc") {
        return;
    }
    let spec = "fnparam/FnParam";
    assert_equal(spec, "fnparam/FnParamTrue.cfg", &rows("InvTrue", "holds"));
    assert_equal(
        spec,
        "fnparam/FnParamFalse.cfg",
        &rows("InvFalse", "violated"),
    );
    both_stop(spec, "fnparam/FnParamStop.cfg", "InvStop");
    assert_equal(
        spec,
        "fnparam/FnParamInside.cfg",
        &rows("InvInside", "holds"),
    );
}

#[test]
fn function_parameter_neighbours_are_refused() {
    let spec = "fnparam/FnParam";
    refused_order(spec, "fnparam/FnParamTwo.cfg", "FnParam.tla:17:12");
    refused_order(spec, "fnparam/FnParamKey.cfg", "FnParam.tla:19:11");
    refused_order(spec, "fnparam/FnParamExcept.cfg", "FnParam.tla:20:14");
}

#[test]
fn sequence_reads_after_a_length_test_agree_with_tlc() {
    if !tlc_available("sequence_reads_after_a_length_test_agree_with_tlc") {
        return;
    }
    let spec = "seqidx/SeqFirst";
    assert_equal(spec, "seqidx/SeqFirstTrue.cfg", &rows("InvTrue", "holds"));
    assert_equal(
        spec,
        "seqidx/SeqFirstFalse.cfg",
        &rows("InvFalse", "violated"),
    );
    both_stop(spec, "seqidx/SeqFirstStop.cfg", "InvStop");
}

#[test]
fn sequence_reads_without_a_length_test_before_them_are_refused() {
    let spec = "seqidx/SeqFirstRefuse";
    for (cfg, place) in [
        ("Late", "10:12"),
        ("Zero", "11:12"),
        ("Else", "12:12"),
        ("Or", "13:10"),
        ("Gt", "14:10"),
        ("Neq", "15:11"),
        ("Lt", "16:10"),
        ("Le", "17:10"),
        ("Tuple", "18:13"),
    ] {
        refused_order(
            spec,
            &format!("seqidx/SeqFirstRefuse{cfg}.cfg"),
            &format!("SeqFirstRefuse.tla:{place}"),
        );
    }
}

#[test]
fn sequence_offsets_agree_with_tlc() {
    if !tlc_available("sequence_offsets_agree_with_tlc") {
        return;
    }
    let spec = "seqidx/SeqOffset";
    assert_equal(spec, "seqidx/SeqOffsetTrue.cfg", &rows("InvTrue", "holds"));
    assert_equal(
        spec,
        "seqidx/SeqOffsetFalse.cfg",
        &rows("InvFalse", "violated"),
    );
    both_stop(spec, "seqidx/SeqOffsetStop.cfg", "InvStop");
}

#[test]
fn sequence_offsets_past_an_end_are_refused() {
    let spec = "seqidx/SeqOffsetRefuse";
    refused_order(
        spec,
        "seqidx/SeqOffsetRefuseOver.cfg",
        "SeqOffsetRefuse.tla:9:12",
    );
    refused_order(
        spec,
        "seqidx/SeqOffsetRefuseIndexZero.cfg",
        "SeqOffsetRefuse.tla:10:17",
    );
    refused_order(
        spec,
        "seqidx/SeqOffsetRefuseMinus.cfg",
        "SeqOffsetRefuse.tla:11:13",
    );
}
