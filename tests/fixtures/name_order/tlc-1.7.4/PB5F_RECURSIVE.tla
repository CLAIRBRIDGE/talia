---- MODULE PB5F_RECURSIVE ----
\* Probe PB5F_RECURSIVE: the reserved word RECURSIVE as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "RECURSIVE"} unless RECURSIVE is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [RECURSIVE |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "RECURSIVE"})
====
