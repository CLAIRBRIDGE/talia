---- MODULE PB5F_SUFFICES ----
\* Probe PB5F_SUFFICES: the reserved word SUFFICES as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "SUFFICES"} unless SUFFICES is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [SUFFICES |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "SUFFICES"})
====
