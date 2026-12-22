---- MODULE PB5F_DEFINE ----
\* Probe PB5F_DEFINE: the reserved word DEFINE as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "DEFINE"} unless DEFINE is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [DEFINE |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "DEFINE"})
====
