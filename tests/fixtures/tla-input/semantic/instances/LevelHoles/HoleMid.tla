---- MODULE HoleMid ----
EXTENDS Naturals
VARIABLES a, b
B(p) == a' = 1 - a /\ b' = b + p
L == INSTANCE HoleLib WITH Op <- B
Inv == L!Inv
====
