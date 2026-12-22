---- MODULE EnabledInstImplicit ----
EXTENDS Naturals
VARIABLES a, b
Abs == INSTANCE EnabledInstAbs
Init == a = 0 /\ b = 0
Next == a' = 1 - a /\ b' = b
Inv == ~Abs!Inv
====
