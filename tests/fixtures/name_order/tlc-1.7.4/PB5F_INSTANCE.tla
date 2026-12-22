---- MODULE PB5F_INSTANCE ----
\* Probe PB5F_INSTANCE: the reserved word INSTANCE as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "INSTANCE"} unless INSTANCE is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [INSTANCE |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "INSTANCE"})
====
