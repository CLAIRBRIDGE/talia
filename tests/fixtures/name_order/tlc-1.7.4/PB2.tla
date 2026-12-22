---- MODULE PB2 ----
\* Probe PB2: does SANY accept a field name that starts with a digit ("1a"),
\* and does the string "1a" then rank at it?
\* Written prediction: accepted (TLA+ allows an identifier that starts with a
\* digit); C1 "1a".
EXTENDS Integers, TLC
TaliaNameOrder == <<[1a |-> TRUE], [aa |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT(<<"C1", CHOOSE s \in {"aa", "1a"} : TRUE>>)
====
