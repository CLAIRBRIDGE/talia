---- MODULE PB5F_LEMMA ----
\* Probe PB5F_LEMMA: the reserved word LEMMA as a field name of the forcing definition.
\* Written prediction (from PB4B: IF, NEW, LAMBDA accepted): accepted, and
\* printed {"aa", "LEMMA"} unless LEMMA is known at start; SF_ and WF_: parse error.
EXTENDS Integers, TLC
TaliaNameOrder == <<[aa |-> TRUE], [LEMMA |-> TRUE]>>
VARIABLES v
Init == v = 0
Next == v' = v
ASSUME PrintT({"aa", "LEMMA"})
====
