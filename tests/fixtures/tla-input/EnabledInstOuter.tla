---- MODULE EnabledInstOuter ----
EXTENDS Naturals
VARIABLE x
Abs == INSTANCE EnabledInstAction WITH a <- x, b <- x
Init == x = 0
Next == x' = 1 - x
Inv == ~ENABLED Abs!A
====
