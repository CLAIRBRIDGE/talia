---- MODULE PB6N3 ----
\* Probe PB6N3: the numeral 2147483647 written as a number TOKEN in the
\* never-evaluated forcing definition, after the field zz.
\* Written prediction: SANY parses it; TLC does not evaluate the definition, so no error; the string ranks at the token: printed {"zz", "2147483647"}.
EXTENDS Integers, TLC
TaliaNameOrder == <<[zz |-> TRUE], 2147483647, [aa |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "2147483647", "zz"})
====
