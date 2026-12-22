---- MODULE CenLemmaInst ----
\* Census X:lemma-as-formula: a LEMMA statement read through an instance.
EXTENDS Naturals
VARIABLE x
I == INSTANCE CenLemmaM
Init == x = 0
Next == x' = 1 - x
Inv == I!Two /\ x <= 1
====
