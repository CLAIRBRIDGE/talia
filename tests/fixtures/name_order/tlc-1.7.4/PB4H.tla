---- MODULE PB4H ----
\* Probe PB4H (the second placement, header names): EXTENDS with FiniteSets; the definition lists
\* aa before FiniteSets and PB4H. Written prediction: the header is met first:
\* printed {"PB4H", "EXTENDS", "Integers", "FiniteSets", "aa"}.
EXTENDS Integers, FiniteSets, TLC
TaliaNameOrder == <<[aa |-> TRUE], [FiniteSets |-> TRUE], [PB4H |-> TRUE], [EXTENDS_ |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "FiniteSets", "PB4H", "Integers", "EXTENDS"})
====
