---- MODULE PB5F_EXTENDS ----
\* Probe PB5F_EXTENDS: the reserved word EXTENDS as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "EXTENDS"} unless EXTENDS is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [EXTENDS |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "EXTENDS"})
====
