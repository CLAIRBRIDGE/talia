import Examples

/-! The axioms of each rule theorem. `scripts/lean/check_lean_emitter_rules.py` reads this output:
only `propext`, `Quot.sound` and `Classical.choice` may occur. -/

#print axioms Emitter.rule_R12
#print axioms Emitter.bullet_binder
#print axioms Emitter.bullet_interval
#print axioms Emitter.bullet_ite
#print axioms Emitter.bullet_parameter
#print axioms Emitter.bullet_record_field
#print axioms Emitter.bullet_argument
#print axioms Emitter.bullet_map
#print axioms Emitter.typeOK_range_holds
#print axioms Emitter.typeOK_drop
#print axioms Emitter.rule_R13
#print axioms Emitter.subset_binder
#print axioms Emitter.subset_filter
#print axioms Emitter.subset_state
#print axioms Emitter.subset_write_insert
#print axioms Emitter.subset_write_remove
#print axioms Emitter.subset_member
#print axioms Emitter.rule_fixed_key_read
#print axioms Emitter.learnTrue_sound
#print axioms Emitter.learnEval_sound
#print axioms Emitter.known_push
#print axioms Emitter.rule_R10
#print axioms Emitter.rule_R10_conj
#print axioms Emitter.rule_R10_conj_last
#print axioms Emitter.rule_R10_case
#print axioms Emitter.rule_case_false
#print axioms Emitter.rule_R8_test
#print axioms Emitter.rule_R8_case_other
#print axioms Emitter.rule_R8_case_same
#print axioms Emitter.rule_R8_binder
#print axioms Emitter.rule_R11
#print axioms Emitter.rule_R11_domain_empty
#print axioms Emitter.rule_R7
#print axioms Emitter.rule_R7_not
#print axioms Emitter.rule_R9
#print axioms Emitter.rule_R9_unused
#print axioms Emitter.rule_R9_self
#print axioms Emitter.rule_R14
#print axioms Emitter.rule_R1
#print axioms Emitter.rule_R6
#print axioms Emitter.rule_R15
#print axioms Emitter.rule_R15_fail
#print axioms Emitter.rule_R3a
#print axioms Emitter.rule_R3b
#print axioms Emitter.rule_R3c
#print axioms Emitter.rule_R3d
#print axioms Emitter.rule_R3e
#print axioms Emitter.rule_R3f
#print axioms Emitter.rule_R3g
