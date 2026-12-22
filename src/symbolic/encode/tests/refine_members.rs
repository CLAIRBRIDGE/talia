use super::*;

#[test]
fn replace_symbol_takes_whole_symbols_only() {
    let text =
        "(and (p map_refine_1) (q map_refine_10 map_refine_1) (r xmap_refine_1 map_refine_1@0))";
    assert_eq!(
        replace_symbol(text, "map_refine_1", "E_0_A"),
        "(and (p E_0_A) (q map_refine_10 E_0_A) (r xmap_refine_1 map_refine_1@0))"
    );
    assert_eq!(
        replace_symbol("map_refine_1", "map_refine_1", "true"),
        "true"
    );
    assert_eq!(
        replace_symbol("map_refine_1map_refine_1 map_refine_1", "map_refine_1", "k"),
        "map_refine_1map_refine_1 k"
    );
}

#[test]
fn written_out_guards_each_member_with_the_domain() {
    let members = vec!["E_0_A".to_string(), "E_0_B".to_string()];
    assert_eq!(
        written_out("(dom m)", "b", "(<= (select (vals m) b) 2)", &members),
        "(and (=> (select (dom m) E_0_A) (<= (select (vals m) E_0_A) 2)) \
         (=> (select (dom m) E_0_B) (<= (select (vals m) E_0_B) 2)))"
    );
    assert_eq!(
        written_out("d", "b", "(p b)", &members[..1]),
        "(=> (select d E_0_A) (p E_0_A))"
    );
    assert_eq!(written_out("d", "b", "(p b)", &[]), "true");
}

#[test]
fn combine_lists_every_tuple_in_order() {
    let fields = vec![
        vec!["false".to_string(), "true".to_string()],
        vec!["A".to_string(), "B".to_string(), "C".to_string()],
    ];
    let all = combine("T", &fields, 6).unwrap();
    assert_eq!(all.len(), 6);
    assert_eq!(all[0], "(T false A)");
    assert_eq!(all[5], "(T true C)");
    assert!(combine("T", &fields, 5).is_none());
    assert_eq!(combine("R", &[], 1).unwrap(), vec!["R".to_string()]);
}

#[test]
fn a_definition_is_closed_only_over_global_names() {
    assert!(closed(
        "(and (=> (select (M_E0_I_domain rp_m) E_0_A) (<= (select (M_E0_I_values rp_m) E_0_A) p_3)) (rp_4 (T_T2_0 rp_m)))"
    ));
    assert!(!closed(
        "(=> (select (M_E0_I_domain rp_m) E_0_A) (<= 0 shared_term_7))"
    ));
    assert!(!closed(
        "(=> (select (M_E0_I_domain rp_m) E_0_A) (<= 0 map_refine_2))"
    ));
    assert!(!closed(
        "(=> (select (M_E0_I_domain rp_m) E_0_A) (= s_1@0 rp_m))"
    ));
}
