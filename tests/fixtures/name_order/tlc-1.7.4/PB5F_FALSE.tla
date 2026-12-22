---- MODULE PB5F_FALSE ----
\* Probe PB5F_FALSE: the reserved word FALSE as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "FALSE"} unless FALSE is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [FALSE |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "FALSE"})
====
