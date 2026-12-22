---- MODULE PB5F_LAMBDA ----
\* Probe PB5F_LAMBDA: the reserved word LAMBDA as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "LAMBDA"} unless LAMBDA is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [LAMBDA |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "LAMBDA"})
====
