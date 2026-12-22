---- MODULE PB4I ----
\* Probe PB4I (non-name strings forced by literals): the definition writes the
\* literals "z w", "", "a-b", "a\"b", "007" in this order; the root later writes
\* them in the reverse order. Written prediction: printed
\* {"aa", "z w", "", "a-b", "a\"b", "007"} (aa is a field token; the literals
\* keep the definition's order).
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], "z w", "", "a-b", "a\"b", "007">>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"007", "a\"b", "a-b", "", "z w", "aa"})
====
