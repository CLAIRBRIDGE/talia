---- MODULE PB5F_ASSUME ----
\* Probe PB5F_ASSUME: the reserved word ASSUME as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "ASSUME"} unless ASSUME is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [ASSUME |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "ASSUME"})
====
