use super::*;

macro_rules! agree {
    ($test:ident, $root:literal, $cfg:literal, [$(($job:literal, $verdict:literal, $states:expr)),+]) => {
        #[test]
        fn $test() {
            if !tlc_available(stringify!($test)) {
                return;
            }
            assert_equal(
                concat!("optflow/", $root),
                concat!("optflow/", $cfg, ".cfg"),
                &[$(($job, $verdict, $states)),+],
            );
        }
    };
}

agree!(
    opt_flow_param_holds_agrees_with_tlc,
    "OptParam",
    "OptParamHolds",
    [("Filled", "holds", Some(9))]
);
agree!(
    opt_flow_param_violated_agrees_with_tlc,
    "OptParam",
    "OptParamViolated",
    [("NoTwo", "violated", None)]
);
agree!(
    opt_flow_copy_holds_agrees_with_tlc,
    "OptCopy",
    "OptCopyHolds",
    [("Known", "holds", Some(3))]
);
agree!(
    opt_flow_copy_violated_agrees_with_tlc,
    "OptCopy",
    "OptCopyViolated",
    [("Same", "violated", None)]
);
agree!(
    opt_flow_int_holds_agrees_with_tlc,
    "OptInt",
    "OptIntHolds",
    [
        ("IntOK", "holds", Some(9)),
        ("UnionOK", "holds", Some(9)),
        ("NullFirst", "holds", Some(9))
    ]
);
agree!(
    opt_flow_int_nat_agrees_with_tlc,
    "OptInt",
    "OptIntNat",
    [("NatOK", "violated", None)]
);
agree!(
    opt_flow_int_null_agrees_with_tlc,
    "OptInt",
    "OptIntNull",
    [("AllInt", "violated", None)]
);
agree!(
    opt_flow_ring_holds_agrees_with_tlc,
    "OptRingRoot",
    "OptRingRoot",
    [("TypeOk", "holds", Some(9))]
);
agree!(
    opt_flow_ring_nat_agrees_with_tlc,
    "OptRingRoot",
    "OptRingRootNat",
    [("NatOk", "violated", None)]
);
agree!(
    opt_flow_seq_holds_agrees_with_tlc,
    "OptSeq",
    "OptSeqHolds",
    [("SeenOK", "holds", Some(71))]
);
agree!(
    opt_flow_seq_nat_agrees_with_tlc,
    "OptSeq",
    "OptSeqNat",
    [("SeenNat", "violated", None)]
);
agree!(
    opt_flow_rec_holds_agrees_with_tlc,
    "OptRec",
    "OptRecHolds",
    [("RecOK", "holds", Some(5))]
);
agree!(
    opt_flow_rec_nat_agrees_with_tlc,
    "OptRec",
    "OptRecNat",
    [("RecNat", "violated", None)]
);
agree!(
    opt_flow_temporal_each_often_agrees_with_tlc,
    "TempQuant",
    "TempQuantEachOften",
    [
        ("EachOften", "holds", Some(2)),
        ("deadlock", "holds", Some(2))
    ]
);
agree!(
    opt_flow_temporal_each_stays_agrees_with_tlc,
    "TempQuant",
    "TempQuantEachStays",
    [
        ("EachStays", "violated", None),
        ("deadlock", "holds", Some(2))
    ]
);
agree!(
    opt_flow_box_later_y_agrees_with_tlc,
    "BoxLater",
    "BoxLaterY",
    [("LaterY", "violated", None), ("deadlock", "holds", Some(2))]
);

agree!(
    opt_flow_leaf_classes_agree_with_tlc,
    "OptLeaf",
    "OptLeaf",
    [
        ("InInt", "violated", None),
        ("InNat", "violated", None),
        ("InStr", "violated", None),
        ("InSeq", "violated", None),
        ("InFn", "violated", None),
        ("InRec", "violated", None),
        ("InTup", "violated", None),
        ("InFilter", "violated", None),
        ("InCap", "violated", None),
        ("InDiff", "violated", None),
        ("InUnion", "violated", None)
    ]
);
agree!(
    opt_flow_rec_null_agrees_with_tlc,
    "OptRec",
    "OptRecNull",
    [("RecNull", "violated", None)]
);
agree!(
    opt_flow_subset_cup_agrees_with_tlc,
    "OptSub",
    "OptSubCup",
    [("SubCup", "holds", Some(3))]
);
agree!(
    opt_flow_subset_cup_first_agrees_with_tlc,
    "OptSub",
    "OptSubCupFin",
    [("SubCupFin", "holds", Some(3))]
);
agree!(
    opt_flow_subset_cup_one_agrees_with_tlc,
    "OptSub",
    "OptSubCupOne",
    [("SubCupOne", "violated", None)]
);

fn both_stop(root: &str, cfg: &str, job: &str, tlc_text: &str, native_text: &str) {
    let report = judge(&format!("optflow/{root}"), &format!("optflow/{cfg}.cfg"));
    let row = report["rows"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["job"] == job)
        .unwrap_or_else(|| panic!("no job {job}: {report:#}"));
    assert_eq!(row["tlc"]["verdict"], "error", "{report:#}");
    assert_eq!(row["native"]["verdict"], "error", "{report:#}");
    let tlc = row["tlc"]["detail"].as_str().unwrap_or_default();
    let native = row["native"]["detail"].as_str().unwrap_or_default();
    assert!(
        tlc.contains(tlc_text),
        "TLC: {tlc_text:?} not in {report:#}"
    );
    assert!(
        native.contains(native_text),
        "native: {native_text:?} not in {report:#}"
    );
}

macro_rules! stops {
    ($test:ident, $root:literal, $cfg:literal, $job:literal, $tlc:literal, $native:literal) => {
        #[test]
        fn $test() {
            if !tlc_available(stringify!($test)) {
                return;
            }
            both_stop($root, $cfg, $job, $tlc, $native);
        }
    };
}

stops!(
    opt_flow_subset_nat_stops_on_both,
    "OptSub",
    "OptSubNat",
    "SubNat",
    "Attempted to check if the non-enumerable value",
    "OptSub.tla:11:17: the none value"
);
stops!(
    opt_flow_subset_finite_stops_on_both,
    "OptSub",
    "OptSubFin",
    "SubFin",
    "Attempted to check if the non-enumerable value",
    "OptSub.tla:12:17: the none value"
);
stops!(
    opt_flow_subset_notin_stops_on_both,
    "OptSub",
    "OptSubNot",
    "SubNot",
    "Attempted to check if the non-enumerable value",
    "OptSub.tla:13:20: the none value"
);
stops!(
    opt_flow_subset_part_stops_on_both,
    "OptSub",
    "OptSubFn",
    "SubFn",
    "Attempted to check if the non-enumerable value",
    "OptSub.tla:14:24: the none value"
);

stops!(
    opt_flow_temporal_some_stop_stops_on_both,
    "TempQuant",
    "TempQuantSomeStop",
    "SomeStop",
    "Attempted to apply function",
    "map lookup key is absent"
);
stops!(
    opt_flow_temporal_each_stop_stops_on_both,
    "TempQuant",
    "TempQuantEachStop",
    "EachStop",
    "Attempted to apply function",
    "map lookup key is absent"
);

stops!(
    opt_flow_box_later_stops_on_both,
    "BoxLater",
    "BoxLater",
    "Later",
    "The second argument of \\div is 0",
    "BoxLater.tal:23:71: division requires a positive divisor"
);

agree!(
    opt_flow_route_definition_cup_agrees_with_tlc,
    "OptRoute",
    "OptRouteDefCup",
    [("InDefCup", "holds", Some(1))]
);
agree!(
    opt_flow_route_function_cup_agrees_with_tlc,
    "OptRoute",
    "OptRouteFnCup",
    [("InFnCup", "holds", Some(1))]
);
stops!(
    opt_flow_route_definition_stops_on_both,
    "OptRoute",
    "OptRouteDef",
    "InDef",
    "Attempted to check if the non-enumerable value",
    "OptRoute.tla:21:16: the none value"
);
stops!(
    opt_flow_route_let_stops_on_both,
    "OptRoute",
    "OptRouteLet",
    "InLet",
    "Attempted to check if the non-enumerable value",
    "OptRoute.tla:23:39: the none value"
);
stops!(
    opt_flow_part_record_stops_on_both,
    "OptPart",
    "OptPartRec",
    "InRec",
    "Attempted to check if the non-enumerable value",
    "OptPart.tla:11:21: the none value"
);
stops!(
    opt_flow_part_sequence_stops_on_both,
    "OptPart",
    "OptPartSeq",
    "InSeq",
    "Attempted to check if the non-enumerable value",
    "OptPart.tla:12:20: the none value"
);
stops!(
    opt_flow_guard_stops_on_both,
    "OptGuard",
    "OptGuard",
    "Small",
    "Attempted to check if the non-enumerable value",
    "OptGuard.tla:8:15: the none value"
);
