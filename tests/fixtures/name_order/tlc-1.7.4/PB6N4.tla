---- MODULE PB6N4 ----
\* Probe PB6N4: the numeral 4294967296 written as a string LITERAL
\* (class S). Written prediction: printed {"zz", "aa", "4294967296"} (fields
\* first, then the literal).
EXTENDS Integers, TLC
TaliaNameOrder == <<[zz |-> TRUE], [aa |-> TRUE], "4294967296">>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "4294967296", "zz"})
====
