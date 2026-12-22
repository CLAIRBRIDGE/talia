---- MODULE PB5F_BOOLEAN ----
\* Probe PB5F_BOOLEAN: the reserved word BOOLEAN as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "BOOLEAN"} unless BOOLEAN is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [BOOLEAN |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "BOOLEAN"})
====
