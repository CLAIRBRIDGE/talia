---- MODULE CastLetRec ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Inv == (* @talia: Bool *) (LET RECURSIVE F(_) F(n) == IF n = 0 THEN 1 ELSE F(n - 1) IN F(0)) = 1
====
