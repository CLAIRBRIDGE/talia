---- MODULE PB5F_OBVIOUS ----
\* Probe PB5F_OBVIOUS: the reserved word OBVIOUS as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "OBVIOUS"} unless OBVIOUS is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [OBVIOUS |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "OBVIOUS"})
====
