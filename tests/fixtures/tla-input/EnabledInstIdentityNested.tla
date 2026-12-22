---- MODULE EnabledInstIdentityNested ----
EXTENDS Naturals
VARIABLES a, b
Abs == INSTANCE EnabledInstIdentityWrapper WITH a <- a, b <- b
Init == a = 0 /\ b = 0
Next == a' = 1 - a /\ b' = b
Inv == ~Abs!Inv
====
