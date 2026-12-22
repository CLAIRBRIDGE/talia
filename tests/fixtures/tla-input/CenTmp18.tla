---- MODULE CenTmp18 ----
\* Census TMP18: THEOREM and LEMMA with proof steps.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == x \in {0, 1}
THEOREM Safe == Init => Inv
  <1>1. Init => x = 0
    OBVIOUS
  <1>2. QED
    BY <1>1 DEF Inv
LEMMA Small == 1 + 1 = 2
  PROOF OBVIOUS
====
