---- MODULE PB5F_UNCHANGED ----
\* Probe PB5F_UNCHANGED: the reserved word UNCHANGED as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "UNCHANGED"} unless UNCHANGED is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [UNCHANGED |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "UNCHANGED"})
====
