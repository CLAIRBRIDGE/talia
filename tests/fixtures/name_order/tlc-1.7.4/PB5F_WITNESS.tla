---- MODULE PB5F_WITNESS ----
\* Probe PB5F_WITNESS: the reserved word WITNESS as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "WITNESS"} unless WITNESS is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [WITNESS |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "WITNESS"})
====
