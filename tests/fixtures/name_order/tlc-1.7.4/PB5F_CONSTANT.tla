---- MODULE PB5F_CONSTANT ----
\* Probe PB5F_CONSTANT: the reserved word CONSTANT as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "CONSTANT"} unless CONSTANT is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [CONSTANT |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "CONSTANT"})
====
