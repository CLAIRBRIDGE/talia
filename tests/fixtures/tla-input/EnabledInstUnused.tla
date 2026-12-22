---- MODULE EnabledInstUnused ----
EXTENDS Naturals
VARIABLE x
Abs == INSTANCE EnabledInstAbs WITH a <- x, b <- x
Init == x = 0
Next == x' = 1 - x
Inv == x \in {0, 1} /\ ~ENABLED Abs!A
====
