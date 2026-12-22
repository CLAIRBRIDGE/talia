---- MODULE PB5F_LOCAL ----
\* Probe PB5F_LOCAL: the reserved word LOCAL as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "LOCAL"} unless LOCAL is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [LOCAL |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "LOCAL"})
====
