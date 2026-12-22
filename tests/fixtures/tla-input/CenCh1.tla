---- MODULE CenCh1 ----
\* Census CH1, CH2: CHOOSE with one answer, and with several answers over integers and Booleans.
EXTENDS Naturals
VARIABLE x, b
Init == x = (CHOOSE n \in 0..3 : n * n = 4) /\ b = (CHOOSE v \in BOOLEAN : TRUE)
Next == x' = (CHOOSE n \in {3, 1, 2} : n > x % 3) % 3 /\ b' = (CHOOSE v \in BOOLEAN : v # b)
Inv == x \in 0..3
====
