---- MODULE PB5F_ASSUMPTION ----
\* Probe PB5F_ASSUMPTION: the reserved word ASSUMPTION as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "ASSUMPTION"} unless ASSUMPTION is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [ASSUMPTION |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "ASSUMPTION"})
====
