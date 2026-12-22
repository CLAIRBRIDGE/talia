---- MODULE PB4J ----
\* Probe PB4J (non-ASCII): does SANY accept a non-ASCII string literal, and
\* does the definition force it? Written prediction: accepted; printed
\* {"été", "abc"} (definition order).
EXTENDS Integers, TLC
TaliaNameOrder == <<"été", "abc">>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"abc", "été"})
====
