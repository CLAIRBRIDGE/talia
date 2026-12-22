---- MODULE PB4B_WF_x ----
\* Probe PB4B_WF_x: is a reserved token accepted as a field name in the forcing
\* definition? Written prediction: no; SANY stops with a parse error, so the
\* whole TLC run fails (exit not 0, no PrintT line).
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [WF_x |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "WF_x"})
====
