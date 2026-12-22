---- MODULE PB5F_CHOOSE ----
\* Probe PB5F_CHOOSE: the reserved word CHOOSE as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "CHOOSE"} unless CHOOSE is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [CHOOSE |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "CHOOSE"})
====
