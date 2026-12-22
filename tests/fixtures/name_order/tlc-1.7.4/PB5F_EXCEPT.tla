---- MODULE PB5F_EXCEPT ----
\* Probe PB5F_EXCEPT: the reserved word EXCEPT as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "EXCEPT"} unless EXCEPT is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [EXCEPT |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "EXCEPT"})
====
