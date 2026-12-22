use super::*;

fn refused(cfg: &str, root: &str, file: &str, place: &str, reason: &str) {
    let out = new_folder(&format!("propfair-{cfg}"));
    let tla = fixture(&format!("propfair/{root}.tla"));
    let cfg_path = fixture(&format!("propfair/{cfg}.cfg"));
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--cfg",
        cfg_path.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(2), "{cfg}: {stderr}");
    let at = fixture(&format!("propfair/{file}"));
    let expected = format!(
        "{}:{place}: not supported by talia import yet: {reason}",
        at.display()
    );
    assert!(
        stderr.contains(&expected),
        "expected {expected:?} in {stderr}"
    );
    assert!(!out.exists(), "a refused import wrote {}", out.display());
}

macro_rules! refused {
    ($test:ident, $cfg:literal, $root:literal, $file:literal, $place:literal, $reason:literal) => {
        #[test]
        fn $test() {
            refused($cfg, $root, $file, $place, $reason);
        }
    };
}

fn text(cfg: &str, root: &str) -> String {
    let out = new_folder(&format!("propfair-text-{cfg}"));
    let tla = fixture(&format!("propfair/{root}.tla"));
    let cfg_path = fixture(&format!("propfair/{cfg}.cfg"));
    let output = talia(&[
        "import",
        tla.to_str().unwrap(),
        "--cfg",
        cfg_path.to_str().unwrap(),
        "--out",
        out.to_str().unwrap(),
    ]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(0), "{cfg}: {stderr}");
    let text = std::fs::read_to_string(out.join(format!("{root}.tal"))).unwrap();
    std::fs::remove_dir_all(&out).unwrap();
    text.lines().map(str::trim).collect::<Vec<_>>().join("\n")
}

fn at(text: &str, part: &str) -> usize {
    text.find(part)
        .unwrap_or_else(|| panic!("{part:?} not in\n{text}"))
}

#[test]
fn prop_fair_bind_order_binds_in_written_order() {
    let text = text("FBindOrder", "FairRoot");
    assert!(
        at(&text, "let a_next = 1") < at(&text, "let b_next = a_next"),
        "{text}"
    );
}

#[test]
fn prop_fair_any_order_nests_the_dependent_binder() {
    let text = text("FAnyOrder", "FairRoot");
    assert!(
        at(&text, "any a_next in {0, 1} {") < at(&text, "any b_next in {a_next} {"),
        "{text}"
    );
}

#[test]
fn prop_fair_t_reads_the_subscript_first() {
    let text = text("FTOrder", "FormsRoot");
    assert!(
        text.contains("always { eventually { abs_a != abs_a && (abs_a == 1 ||"),
        "{text}"
    );
    let text = text_of_qin();
    assert!(
        text.contains("always { eventually { abs_vars' != abs_vars && abs_a == 1 - abs_a } }")
            || text
                .contains("always { eventually { abs_vars != abs_vars && abs_a == 1 - abs_a } }"),
        "{text}"
    );
}

fn text_of_qin() -> String {
    text("QIn", "Q")
}

#[test]
fn prop_fair_qin_compares_the_bound_next_value() {
    let text = text_of_qin();
    assert!(
        text.contains("eventually { always { if True {\nlet a_next = 1 - abs_a"),
        "{text}"
    );
    assert!(
        text.contains("a_next != abs_vars")
            || text.contains("(a_next) != abs_vars")
            || text.contains("[a_next] != abs_vars"),
        "{text}"
    );
}

refused!(
    prop_fair_direct_is_refused,
    "FDirect",
    "DirectRoot",
    "DirectRoot.tla",
    "8:6",
    "WF or SF inside a PROPERTY (census TMP10)"
);
refused!(
    prop_fair_q_out_is_refused,
    "QOut",
    "Q",
    "Q.tla",
    "10:9",
    "fairness inside PROPERTY POut: POut (Q.tla:10:1): WF/SF in Q over the instanced action Abs!Go: TLC computes its ENABLED with the substitution applied to the primed variables; this translation does not reproduce it"
);
refused!(
    prop_fair_q3_in_is_refused,
    "Q3In",
    "Q3",
    "Q3Abs.tla",
    "4:15",
    "fairness inside PROPERTY PIn: PIn (Q3.tla:8:1) -> Abs!AFair (Q3Abs.tla:6:1) [INSTANCE Abs of Q3Abs at Q3.tla:6:1]: abstract prime a' is read before it is assigned; TLC stops at this read"
);
refused!(
    prop_fair_r_p_is_refused,
    "RP",
    "R",
    "RAbs.tla",
    "6:13",
    "fairness inside PROPERTY P: P (R.tla:8:1) -> Abs!Spec (RAbs.tla:7:1) [INSTANCE Abs of RAbs at R.tla:6:1]: the integer arithmetic 1 - Abs!a is not constant within TLC 1.7.4's range for this translation"
);
refused!(
    prop_fair_r_l_is_refused,
    "RL",
    "R",
    "RAbs.tla",
    "8:11",
    "ENABLED inside the instanced module RAbs, whose variables a, b are substituted: TLC lets the primed variables of RAbs take any value there; this translation does not reproduce it"
);
refused!(
    prop_fair_s_i_is_refused,
    "SI",
    "S",
    "SAbs.tla",
    "5:9",
    "ENABLED inside the instanced module SAbs, whose variables a, b are substituted: TLC lets the primed variables of SAbs take any value there; this translation does not reproduce it"
);
refused!(
    prop_fair_empty_all_is_refused,
    "FEmptyAll",
    "FairRoot",
    "FairAbs.tla",
    "25:23",
    "fairness inside PROPERTY PEmptyAll: PEmptyAll (FairRoot.tla:20:1) -> Abs!PEmptyAll (FairAbs.tla:25:1) [INSTANCE Abs of FairAbs at FairRoot.tla:6:1]: the fairness family domain {} is not proved non-empty; over an empty domain the property is TRUE, and TLC 1.7.4 stops on a tautology"
);
refused!(
    prop_fair_bind_early_is_refused,
    "FBindEarly",
    "FairRoot",
    "FairAbs.tla",
    "27:15",
    "fairness inside PROPERTY PEarly: PEarly (FairRoot.tla:22:1) -> Abs!PEarly (FairAbs.tla:28:1) [INSTANCE Abs of FairAbs at FairRoot.tla:6:1]: abstract prime a' is read before it is assigned; TLC stops at this read"
);
refused!(
    prop_fair_r_bool_l_is_refused,
    "RBoolL",
    "AliasRoot",
    "AliasAbs.tla",
    "7:11",
    "ENABLED inside the instanced module AliasAbs, whose variables a, b are substituted: TLC lets the primed variables of AliasAbs take any value there; this translation does not reproduce it"
);
refused!(
    prop_fair_s_bool_is_refused,
    "SBool",
    "AliasRoot",
    "AliasAbs.tla",
    "8:9",
    "ENABLED inside the instanced module AliasAbs, whose variables a, b are substituted: TLC lets the primed variables of AliasAbs take any value there; this translation does not reproduce it"
);
refused!(
    prop_fair_plain_stay_is_refused,
    "FPlainStay",
    "PlainStayRoot",
    "PlainStayAbs.tla",
    "4:8",
    "ENABLED inside the instanced module PlainStayAbs, whose variables a are substituted: TLC lets the primed variables of PlainStayAbs take any value there; this translation does not reproduce it"
);
refused!(
    prop_fair_if_is_refused,
    "FIf",
    "FormsRoot",
    "FormsAbs.tla",
    "4:8",
    "fairness inside PROPERTY PIf: PIf (FormsRoot.tla:10:1) -> Abs!PIf (FormsAbs.tla:26:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: IF around primed variables in the fair action"
);
refused!(
    prop_fair_case_is_refused,
    "FCase",
    "FormsRoot",
    "FormsAbs.tla",
    "5:10",
    "fairness inside PROPERTY PCase: PCase (FormsRoot.tla:11:1) -> Abs!PCase (FormsAbs.tla:27:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: CASE around primed variables in the fair action"
);
refused!(
    prop_fair_if_guard_read_is_refused,
    "FIfGuardRead",
    "FormsRoot",
    "FormsAbs.tla",
    "6:14",
    "fairness inside PROPERTY PIfRead: PIfRead (FormsRoot.tla:12:1) -> Abs!PIfRead (FormsAbs.tla:28:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: abstract prime a' is read before it is assigned; TLC stops at this read"
);
refused!(
    prop_fair_case_guard_read_is_refused,
    "FCaseGuardRead",
    "FormsRoot",
    "FormsAbs.tla",
    "7:18",
    "fairness inside PROPERTY PCaseRead: PCaseRead (FormsRoot.tla:13:1) -> Abs!PCaseRead (FormsAbs.tla:29:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: abstract prime a' is read before it is assigned; TLC stops at this read"
);
refused!(
    prop_fair_implies_is_refused,
    "FImplies",
    "FormsRoot",
    "FormsAbs.tla",
    "8:20",
    "fairness inside PROPERTY PImplies: PImplies (FormsRoot.tla:14:1) -> Abs!PImplies (FormsAbs.tla:30:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: => around primed variables in the fair action"
);
refused!(
    prop_fair_all_action_is_refused,
    "FAllAction",
    "FormsRoot",
    "FormsAbs.tla",
    "9:9",
    "fairness inside PROPERTY PAll: PAll (FormsRoot.tla:15:1) -> Abs!PAll (FormsAbs.tla:31:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: bounded \\A around primed variables in the fair action"
);
refused!(
    prop_fair_reverse_is_refused,
    "FReverse",
    "FormsRoot",
    "FormsAbs.tla",
    "10:16",
    "fairness inside PROPERTY PReverse: PReverse (FormsRoot.tla:16:1) -> Abs!PReverse (FormsAbs.tla:32:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: abstract prime a' is read before it is assigned; TLC stops at this read"
);
refused!(
    prop_fair_point_is_refused,
    "FPoint",
    "FormsRoot",
    "FormsAbs.tla",
    "11:10",
    "fairness inside PROPERTY PPoint: PPoint (FormsRoot.tla:17:1) -> Abs!PPoint (FormsAbs.tla:33:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: abstract prime f' is read before it is assigned; TLC stops at this read"
);
refused!(
    prop_fair_computed_prime_is_refused,
    "FComputedPrime",
    "FormsRoot",
    "FormsAbs.tla",
    "12:14",
    "fairness inside PROPERTY PComputed: PComputed (FormsRoot.tla:18:1) -> Abs!PComputed (FormsAbs.tla:34:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: abstract prime a' is read before it is assigned; TLC stops at this read"
);
refused!(
    prop_fair_negated_prime_is_refused,
    "FNegatedPrime",
    "FormsRoot",
    "FormsAbs.tla",
    "13:14",
    "fairness inside PROPERTY PNegated: PNegated (FormsRoot.tla:19:1) -> Abs!PNegated (FormsAbs.tla:35:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: abstract prime a' is read before it is assigned; TLC stops at this read"
);
refused!(
    prop_fair_lazy_use_is_refused,
    "FLazyUse",
    "FormsRoot",
    "FormsAbs.tla",
    "14:12",
    "fairness inside PROPERTY PLazyUse: PLazyUse (FormsRoot.tla:20:1) -> Abs!PLazyUse (FormsAbs.tla:36:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: LET around primed variables in the fair action"
);
refused!(
    prop_fair_lazy_unused_is_refused,
    "FLazyUnused",
    "FormsRoot",
    "FormsAbs.tla",
    "15:15",
    "fairness inside PROPERTY PLazyUnused: PLazyUnused (FormsRoot.tla:21:1) -> Abs!PLazyUnused (FormsAbs.tla:37:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: LET around primed variables in the fair action"
);
refused!(
    prop_fair_unchanged_expr_is_refused,
    "FUnchangedExpr",
    "FormsRoot",
    "FormsAbs.tla",
    "16:18",
    "fairness inside PROPERTY PUnchangedExpr: PUnchangedExpr (FormsRoot.tla:22:1) -> Abs!PUnchangedExpr (FormsAbs.tla:38:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: UNCHANGED expression around primed variables in the fair action"
);
refused!(
    prop_fair_choose_action_is_refused,
    "FChooseAction",
    "FormsRoot",
    "FormsAbs.tla",
    "17:17",
    "fairness inside PROPERTY PChoice: PChoice (FormsRoot.tla:23:1) -> Abs!PChoice (FormsAbs.tla:39:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: CHOOSE around primed variables in the fair action"
);
refused!(
    prop_fair_function_action_is_refused,
    "FFunctionAction",
    "FormsRoot",
    "FormsAbs.tla",
    "19:19",
    "fairness inside PROPERTY PFunction: PFunction (FormsRoot.tla:24:1) -> Abs!PFunction (FormsAbs.tla:40:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: function-valued action around primed variables in the fair action"
);
refused!(
    prop_fair_frame_is_refused,
    "FFrame",
    "FormsRoot",
    "FormsAbs.tla",
    "41:20",
    "fairness inside PROPERTY PMissing: PMissing (FormsRoot.tla:25:1) -> Abs!PMissing (FormsAbs.tla:41:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: the fairness subscript reads unassigned abstract prime b'; the required change cannot be evaluated"
);
refused!(
    prop_fair_infinite_is_refused,
    "FInfinite",
    "FormsRoot",
    "FormsAbs.tla",
    "21:20",
    "fairness inside PROPERTY PInfinite: PInfinite (FormsRoot.tla:26:1) -> Abs!PInfinite (FormsAbs.tla:42:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: the enabledness domain Nat is not proved finite and enumerable under the narrow rule"
);
refused!(
    prop_fair_error_branch_is_refused,
    "FErrorBranch",
    "FormsRoot",
    "FormsAbs.tla",
    "24:41",
    "fairness inside PROPERTY PErrorBranch: PErrorBranch (FormsRoot.tla:28:1) -> Abs!PErrorBranch (FormsAbs.tla:44:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: a mapping, action or subscript read can stop where the generated property evaluates it; totality is not proved"
);
refused!(
    prop_fair_error_first_is_refused,
    "FErrorFirst",
    "FormsRoot",
    "FormsAbs.tla",
    "25:25",
    "fairness inside PROPERTY PErrorFirst: PErrorFirst (FormsRoot.tla:29:1) -> Abs!PErrorFirst (FormsAbs.tla:45:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: a mapping, action or subscript read can stop where the generated property evaluates it; totality is not proved"
);
refused!(
    prop_fair_family_infinite_is_refused,
    "FFamilyInfinite",
    "FormsRoot",
    "FormsAbs.tla",
    "47:29",
    "fairness inside PROPERTY PFamilyInfinite: PFamilyInfinite (FormsRoot.tla:31:1) -> Abs!PFamilyInfinite (FormsAbs.tla:47:1) [INSTANCE Abs of FormsAbs at FormsRoot.tla:7:1]: the fairness family domain Nat is not a constant finite enumerable set"
);
refused!(
    prop_fair_quant_narrow_is_refused,
    "FQuantNarrow",
    "DynamicRoot",
    "FormsAbs.tla",
    "23:27",
    "fairness inside PROPERTY PDynamicExists: PDynamicExists (DynamicRoot.tla:9:1) -> Abs!PDynamicExists (FormsAbs.tla:43:1) [INSTANCE Abs of FormsAbs at DynamicRoot.tla:7:1]: the enabledness domain Abs!D (action existential requires a constant domain) is not proved finite and enumerable under the narrow rule"
);
refused!(
    prop_fair_family_state_is_refused,
    "FFamilyState",
    "DynamicRoot",
    "FormsAbs.tla",
    "46:26",
    "fairness inside PROPERTY PFamilyState: PFamilyState (DynamicRoot.tla:10:1) -> Abs!PFamilyState (FormsAbs.tla:46:1) [INSTANCE Abs of FormsAbs at DynamicRoot.tla:7:1]: the fairness family domain Abs!D reads state; a fixed finite temporal family is required"
);
refused!(
    prop_fair_let_origin_is_refused,
    "FLetOrigin",
    "LetRoot",
    "QAbs.tla",
    "6:10",
    "fairness inside PROPERTY P: P (LetRoot.tla:7:1) -> Local!AFair (QAbs.tla:6:1) [INSTANCE Local of QAbs at LetRoot.tla:7:10]: the abstract variable origin of Local!Go is unavailable or outside the admitted instance path; ENABLED must bind abstract primes before substitution"
);
refused!(
    prop_fair_nested_is_refused,
    "FNested",
    "NestedRoot",
    "NestedAbs.tla",
    "3:1",
    "fairness inside PROPERTY P: P (NestedRoot.tla:8:1) -> Abs!P (NestedAbs.tla:4:1) -> Abs!Inner!AFair (QAbs.tla:6:1) [INSTANCE Inner of QAbs at NestedAbs.tla:3:1] [INSTANCE Abs of NestedAbs at NestedRoot.tla:6:1]: NestedAbs: an INSTANCE inside an instanced module"
);
refused!(
    prop_fair_outer_subscript_is_refused,
    "FOuterSubscript",
    "SubscriptRoot",
    "SubscriptRoot.tla",
    "10:6",
    "fairness inside PROPERTY P: P (SubscriptRoot.tla:10:1): WF/SF in SubscriptRoot over the instanced action LocalGo via subscript Abs!vars: TLC computes its ENABLED with the substitution applied to the primed variables; this translation does not reproduce it"
);
refused!(
    prop_fair_error_later_is_refused,
    "FErrorLater",
    "MapErrorRoot",
    "QAbs.tla",
    "4:14",
    "fairness inside PROPERTY P: P (MapErrorRoot.tla:9:1) -> Abs!AFair (QAbs.tla:6:1) [INSTANCE Abs of QAbs at MapErrorRoot.tla:7:1]: a mapping, action or subscript read can stop where the generated property evaluates it; totality is not proved"
);
refused!(
    prop_fair_overflow_is_refused,
    "FOverflow",
    "RangeRoot",
    "RangeAbs.tla",
    "4:22",
    "fairness inside PROPERTY P: P (RangeRoot.tla:8:1) -> Abs!P (RangeAbs.tla:5:1) [INSTANCE Abs of RangeAbs at RangeRoot.tla:6:1]: the integer arithmetic 2147483647 + 1 is not constant within TLC 1.7.4's range for this translation"
);
refused!(
    prop_fair_view_is_refused,
    "FView",
    "ReduceRoot",
    "ReduceRoot.tla",
    "8:39",
    "fairness on a formula that is not built from the actions of Next (census TMP4)"
);
refused!(
    prop_fair_sym_is_refused,
    "FSym",
    "ReduceRoot",
    "ReduceRoot.tla",
    "8:39",
    "fairness on a formula that is not built from the actions of Next (census TMP4)"
);
refused!(
    prop_fair_view_named_is_refused,
    "FViewNamed",
    "ReduceNamed",
    "FViewNamed.cfg",
    "4:6",
    "fairness inside PROPERTY P: P (ReduceNamed.tla:13:1) -> Abs!P (ReduceAbs.tla:5:1) [INSTANCE Abs of ReduceAbs at ReduceNamed.tla:11:1]: VIEW with this fairness property is not supported; TLC's reduced liveness graph is not reproduced"
);
refused!(
    prop_fair_sym_named_is_refused,
    "FSymNamed",
    "ReduceNamed",
    "FSymNamed.cfg",
    "4:10",
    "fairness inside PROPERTY P: P (ReduceNamed.tla:13:1) -> Abs!P (ReduceAbs.tla:5:1) [INSTANCE Abs of ReduceAbs at ReduceNamed.tla:11:1]: SYMMETRY with this fairness property is not supported; TLC's symmetry reduction is unsound for liveness"
);
