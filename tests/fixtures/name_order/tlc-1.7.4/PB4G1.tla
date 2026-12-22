---- MODULE PB4G1 ----
\* Probe PB4G1 (the first placement, keep()'s place): the definition after VARIABLES.
\* Written prediction: v_x is met at VARIABLES: printed {"v_x", "aa"}.
EXTENDS Integers, TLC
VARIABLES v_x
TaliaNameOrder == <<[aa |-> TRUE], [v_x |-> TRUE]>>
Init == v_x = 0
Next == v_x' = v_x
ASSUME PrintT({"aa", "v_x"})
====
