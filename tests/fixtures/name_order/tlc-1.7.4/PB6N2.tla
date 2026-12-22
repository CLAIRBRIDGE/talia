---- MODULE PB6N2 ----
\* Probe PB6N2: the numeral 2147483648 written as a number TOKEN in the
\* never-evaluated forcing definition, after the field zz.
\* Written prediction: TLC stops with an error about a number too big (semantics.md:236), before or at the ASSUME; no PrintT line.
EXTENDS Integers, TLC
TaliaNameOrder == <<[zz |-> TRUE], 2147483648, [aa |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "2147483648", "zz"})
====
