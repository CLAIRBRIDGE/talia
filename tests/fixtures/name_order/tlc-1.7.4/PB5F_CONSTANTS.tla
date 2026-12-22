---- MODULE PB5F_CONSTANTS ----
\* Probe PB5F_CONSTANTS: the reserved word CONSTANTS as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "CONSTANTS"} unless CONSTANTS is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [CONSTANTS |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "CONSTANTS"})
====
