---- MODULE CenCtl1 ----
\* Census CTL1, CTL2: IF THEN ELSE and CASE with OTHER.
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = CASE x = 0 -> 1 [] x = 1 -> 2 [] OTHER -> 0
Inv == IF x = 2 THEN x > 1 ELSE x < 2
====
