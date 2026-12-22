---- MODULE PB5F_CASE ----
\* Probe PB5F_CASE: the reserved word CASE as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "CASE"} unless CASE is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [CASE |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "CASE"})
====
