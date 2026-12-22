---- MODULE PB5F_TEMPORAL ----
\* Probe PB5F_TEMPORAL: the reserved word TEMPORAL as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "TEMPORAL"} unless TEMPORAL is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [TEMPORAL |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "TEMPORAL"})
====
