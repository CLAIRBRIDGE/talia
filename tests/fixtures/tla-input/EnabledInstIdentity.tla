---- MODULE EnabledInstIdentity ----
EXTENDS Naturals
VARIABLES a, b
Abs == INSTANCE EnabledInstAbs WITH a <- a, b <- b
Init == a = 0 /\ b = 0
Next == a' = 1 - a /\ b' = b
Inv == ~Abs!Inv
====
