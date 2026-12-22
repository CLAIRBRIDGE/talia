---- MODULE PB5F_OMITTED ----
\* Probe PB5F_OMITTED: the reserved word OMITTED as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "OMITTED"} unless OMITTED is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [OMITTED |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "OMITTED"})
====
