---- MODULE PB4G2 ----
\* Probe PB4G2 (the first placement, keep()'s place): the definition between EXTENDS and VARIABLES.
\* Written prediction: the definition decides: printed {"aa", "v_x"}.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [v_x |-> TRUE]>>
VARIABLES v_x
Init == v_x = 0
Next == v_x' = v_x
ASSUME PrintT({"aa", "v_x"})
====
