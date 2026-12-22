use super::*;

#[test]
fn counter_agrees_with_tlc() {
    if !tlc_available("counter_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "Counter",
        "Counter.cfg",
        &[
            ("InRange", "holds", Some(4)),
            ("TypeOK", "holds", Some(4)),
            ("Back", "holds", Some(4)),
            ("Up", "holds", Some(4)),
            ("deadlock", "holds", Some(4)),
        ],
    );
}

#[test]
fn jugs_agree_with_tlc() {
    if !tlc_available("jugs_agree_with_tlc") {
        return;
    }
    assert_equal(
        "Jugs",
        "Jugs.cfg",
        &[
            ("TypeOK", "holds", Some(16)),
            ("NotSolved", "violated", None),
            ("deadlock", "holds", Some(16)),
        ],
    );
}

#[test]
fn the_other_fixtures_agree_with_tlc() {
    if !tlc_available("the_other_fixtures_agree_with_tlc") {
        return;
    }
    for (spec, cfg) in [
        ("Mailbox", "Mailbox.cfg"),
        ("Procs", "Procs.cfg"),
        ("Procs", "ProcsLive.cfg"),
        ("Queue", "Queue.cfg"),
        ("Stuck", "Stuck.cfg"),
        ("Merge", "Merge.cfg"),
        ("Merge", "MergeSym.cfg"),
        ("NamedAssume", "NamedAssume.cfg"),
        ("SymDef", "SymDef.cfg"),
        ("MultiMod", "MultiMod.cfg"),
        ("ReservedName", "ReservedName.cfg"),
    ] {
        let report = judge(spec, cfg);
        assert_eq!(report["equal"], true, "{spec} with {cfg}: {report:#}");
    }
}

#[test]
fn enabled_agrees_with_tlc() {
    if !tlc_available("enabled_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "Enabled",
        "Enabled.cfg",
        &[
            ("TwoWhenStuck", "holds", Some(13)),
            ("NotStuck", "violated", None),
            ("deadlock", "deadlock", None),
        ],
    );
}

#[test]
fn instance_and_infix_symbol_agree_with_tlc() {
    if !tlc_available("instance_and_infix_symbol_agree_with_tlc") {
        return;
    }
    assert_equal(
        "Inst",
        "Inst.cfg",
        &[
            ("Ok", "holds", Some(6)),
            ("Wrap", "holds", Some(6)),
            ("deadlock", "holds", Some(6)),
        ],
    );
    assert_equal(
        "Inst",
        "InstScoped.cfg",
        &[
            ("Ok", "holds", Some(4)),
            ("Wrap", "holds", Some(4)),
            ("deadlock", "holds", Some(4)),
        ],
    );
}

#[test]
fn property_parts_agree_with_tlc() {
    if !tlc_available("property_parts_agree_with_tlc") {
        return;
    }
    assert_equal(
        "Refine",
        "Refine.cfg",
        &[
            ("Spec", "holds", Some(4)),
            ("Start", "holds", Some(4)),
            ("Mono", "holds", Some(4)),
            ("Bad", "violated", None),
            ("NotStart", "violated", None),
            ("deadlock", "deadlock", None),
        ],
    );
}

#[test]
fn init_as_a_set_agrees_with_tlc() {
    if !tlc_available("init_as_a_set_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "InitSet",
        "InitSet.cfg",
        &[("Typed", "holds", Some(8)), ("deadlock", "deadlock", None)],
    );
    assert_equal(
        "InitSet",
        "InitSetKnown.cfg",
        &[("Typed", "holds", Some(4)), ("deadlock", "deadlock", None)],
    );
}

#[test]
fn records_of_two_field_sets_agree_with_tlc() {
    if !tlc_available("records_of_two_field_sets_agree_with_tlc") {
        return;
    }
    assert_equal(
        "Shapes",
        "Shapes.cfg",
        &[
            ("TypeOK", "holds", Some(19)),
            ("ReadsHaveNoValue", "holds", Some(19)),
            ("NotWrite1", "violated", None),
            ("deadlock", "deadlock", None),
        ],
    );
}

#[test]
fn functions_used_as_sequences_agree_with_tlc() {
    if !tlc_available("functions_used_as_sequences_agree_with_tlc") {
        return;
    }
    assert_equal(
        "SeqFun",
        "SeqFun.cfg",
        &[
            ("TypeOK", "holds", Some(7)),
            ("Bits", "holds", Some(7)),
            ("Full", "holds", Some(7)),
            ("deadlock", "deadlock", None),
        ],
    );
}

#[test]
fn except_on_a_sequence_agrees_with_tlc() {
    if !tlc_available("except_on_a_sequence_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "SeqExcept",
        "SeqExcept.cfg",
        &[("Ok", "holds", Some(4)), ("deadlock", "holds", Some(4))],
    );
}

#[test]
fn a_recursive_operator_agrees_with_tlc() {
    if !tlc_available("a_recursive_operator_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "Recur",
        "Recur.cfg",
        &[
            ("Total", "holds", Some(8)),
            ("Small", "violated", None),
            ("deadlock", "deadlock", None),
        ],
    );
}

#[test]
fn annotated_specs_agree_with_tlc() {
    if !tlc_available("annotated_specs_agree_with_tlc") {
        return;
    }
    for spec in ["Annot", "AnnotFile"] {
        assert_equal(
            spec,
            &format!("{spec}.cfg"),
            &[
                ("Empty", "holds", Some(8)),
                ("SomeDown", "violated", None),
                ("deadlock", "deadlock", None),
            ],
        );
    }
}

#[test]
fn an_instance_inside_an_instanced_module_agrees_with_tlc() {
    if !tlc_available("an_instance_inside_an_instanced_module_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "InstNest",
        "InstNest.cfg",
        &[
            ("Inv", "holds", Some(4)),
            ("Small", "violated", None),
            ("deadlock", "deadlock", None),
        ],
    );
}

#[test]
fn a_lone_model_value_of_an_enum_agrees_with_tlc() {
    if !tlc_available("a_lone_model_value_of_an_enum_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "LoneMember",
        "LoneMember.cfg",
        &[("Inv", "holds", Some(4)), ("deadlock", "deadlock", None)],
    );
}

#[test]
fn if_with_temporal_branches_agrees_with_tlc() {
    if !tlc_available("if_with_temporal_branches_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "TempIf",
        "TempIf.cfg",
        &[
            ("Ends", "holds", Some(4)),
            ("Wrong", "violated", None),
            ("deadlock", "deadlock", None),
        ],
    );
}

#[test]
fn cfg_sets_that_share_model_values_agree_with_tlc() {
    if !tlc_available("cfg_sets_that_share_model_values_agree_with_tlc") {
        return;
    }
    assert_equal(
        "EnumShare",
        "EnumShare.cfg",
        &[
            ("Inv", "holds", Some(8)),
            ("NotChosen", "violated", None),
            ("deadlock", "deadlock", None),
        ],
    );
}

#[test]
fn a_spec_behind_two_names_agrees_with_tlc() {
    if !tlc_available("a_spec_behind_two_names_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "SpecNames",
        "SpecNames.cfg",
        &[
            ("Reaches", "holds", Some(3)),
            ("deadlock", "deadlock", None),
        ],
    );
}

#[test]
fn a_module_reached_twice_agrees_with_tlc() {
    if !tlc_available("a_module_reached_twice_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "DupDef",
        "DupDef.cfg",
        &[("Inv", "holds", Some(4)), ("deadlock", "deadlock", None)],
    );
}

#[test]
fn fairness_under_a_quantifier_that_the_action_does_not_read_agrees_with_tlc() {
    if !tlc_available("fairness_under_a_quantifier_that_the_action_does_not_read_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "VacuousFair",
        "VacuousFair.cfg",
        &[
            ("Reaches", "holds", Some(3)),
            ("deadlock", "deadlock", None),
        ],
    );
}

#[test]
fn choose_in_tlc_order_agrees_with_tlc() {
    if !tlc_available("choose_in_tlc_order_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "ChooseOrder",
        "ChooseOrder.cfg",
        &[
            ("FirstIsBeta", "holds", Some(3)),
            ("deadlock", "holds", Some(3)),
        ],
    );
}

#[test]
fn operator_arguments_and_let_with_parameters_agree_with_tlc() {
    if !tlc_available("operator_arguments_and_let_with_parameters_agree_with_tlc") {
        return;
    }
    assert_equal(
        "OpArg",
        "OpArg.cfg",
        &[
            ("Picked", "holds", Some(5)),
            ("Three", "holds", Some(5)),
            ("Twice", "holds", Some(5)),
            ("Bad", "violated", None),
            ("deadlock", "deadlock", None),
        ],
    );
}

#[test]
fn select_seq_agrees_with_tlc() {
    if !tlc_available("select_seq_agrees_with_tlc") {
        return;
    }
    assert_equal(
        "SelSeq",
        "SelSeq.cfg",
        &[
            ("OddsAreOnes", "holds", Some(15)),
            ("Evens", "violated", None),
            ("TwosKept", "holds", Some(15)),
            ("deadlock", "deadlock", None),
        ],
    );
}
