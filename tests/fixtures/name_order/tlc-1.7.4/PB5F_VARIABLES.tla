---- MODULE PB5F_VARIABLES ----
\* Probe PB5F_VARIABLES: the reserved word VARIABLES as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "VARIABLES"} unless VARIABLES is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [VARIABLES |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "VARIABLES"})
====
