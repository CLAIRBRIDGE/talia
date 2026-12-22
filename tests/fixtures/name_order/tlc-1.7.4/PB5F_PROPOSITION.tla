---- MODULE PB5F_PROPOSITION ----
\* Probe PB5F_PROPOSITION: the reserved word PROPOSITION as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "PROPOSITION"} unless PROPOSITION is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [PROPOSITION |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "PROPOSITION"})
====
