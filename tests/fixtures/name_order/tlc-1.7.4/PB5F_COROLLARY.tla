---- MODULE PB5F_COROLLARY ----
\* Probe PB5F_COROLLARY: the reserved word COROLLARY as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "COROLLARY"} unless COROLLARY is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [COROLLARY |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "COROLLARY"})
====
