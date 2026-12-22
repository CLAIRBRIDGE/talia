---- MODULE PB5F_THEOREM ----
\* Probe PB5F_THEOREM: the reserved word THEOREM as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "THEOREM"} unless THEOREM is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [THEOREM |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "THEOREM"})
====
